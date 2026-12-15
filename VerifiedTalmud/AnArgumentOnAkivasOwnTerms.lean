import VerifiedTalmud.Catalog
/-! 82a:12. Read the short reply as a conditional argument on Rabbi Akiva’s premises. The aligned explanation supplies the restriction to a sin offering. Apply the conditional only after granting the premise. -/
namespace Talmud.AnArgumentOnAkivasOwnTerms
open Catalog

def words : List String := ["לדבריו", "דר\"ע", "קאמר:"]

abbrev internal (acceptsPremise restricted : Bool) := acceptsPremise = true → restricted = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["דר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 2 = ["לדבריו", "דר\"ע"]) ∧
    (internal false false ∧ ¬ internal true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) (h : internal true r) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 1 = ["קאמר:"]) ∧
    (r = true) := by
  refine ⟨by decide, ?_⟩
  exact h rfl

end Talmud.AnArgumentOnAkivasOwnTerms
