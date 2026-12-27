import Question84
open scoped Classical
open Equiv P18
universe u
namespace Question84
def Recovery : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
  (Set.range (polyNat G)).ncard = N G ↔
  ∀ B : Block G, ∀ c d : Perm V, genuine G B c → genuine G B d →
    (relations G).mkQ (productRow B c d) ∈ words G (N G - 1)
def Count : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
  (Set.range (polyNat G)).ncard = Module.finrank ℚ (words G (N G - 1))
def Stable : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
  (Set.range (polyNat G)).ncard = N G ↔ ∃ k, stable G k ∧ recoverAt G k
def Balance : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
  (Set.range (polyNat G)).ncard = N G ↔
    ∀ D E : Orient G, (∀ b ∈ box (Fintype.card V),
      lead D b - lead E b = correction E b - correction D b) → sameLong D E
example : Recovery := P18.classification
example : Count := P18.number
example : Stable := P18.classification_stable
example : Balance := P18.classification_layers
#print Recovery
#print Count
#print Stable
#print Balance
#print axioms Recovery
#print axioms Count
#print axioms Stable
#print axioms Balance
end Question84
