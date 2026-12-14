import VerifiedTalmud.Catalog
/-! 64b:8–9. The flags mark that the general term is repeated and that a detail stands between. Then it is expansion, limitation and expansion, which includes everything, not generalization and detail. One detail excludes land, one slaves and one documents: three. Another (“alive”) serves Rav’s rule of returning the principal as stolen. -/
namespace Talmud.ExpansionLimitationExpansion
open Catalog

def paragraph8 : List String := ["דתנא", "דבי", "ר'", "ישמעאל", "במים", "במים", "ב'", "פעמים", "אין", "זה", "כלל", "ופרט", "אלא", "ריבה", "ומיעט", "וריבה", "ריבה", "הכל"]
def paragraph9 : List String := ["מאי", "רבי", "רבי", "כל", "מילי", "אי", "הכי", "כל", "הני", "פרטי", "למה", "לי", "חד", "למעוטי", "קרקע", "וחד", "למעוטי", "עבדים", "וחד", "למעוטי", "שטרות", "גניבה", "וחיים", "לכדרב", "דאמר", "אחייה", "לקרן", "כעין", "שגנב"]

def words : List String := paragraph8 ++ paragraph9
abbrev inclusionMode (repeatedGeneral detailBetween : Bool) : Bool := repeatedGeneral && detailBetween
abbrev excludedItems (land slaves deeds : Nat) : Nat := land + slaves + deeds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 2 = ["ישמעאל", "במים"]) else
  if p = «rav» then decide ((words.drop 41).take 1 = ["לכדרב"]) else
  false

theorem textualCase (r d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 8 = ["אין", "זה", "כלל", "ופרט", "אלא", "ריבה", "ומיעט", "וריבה"]) ∧
    (inclusionMode r d = true ↔ r = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence (l s d : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 3 = ["חד", "למעוטי", "קרקע"]) ∧
    (l = 1 → s = 1 → d = 1 → excludedItems l s d = 3) := by
  refine ⟨by decide, ?_⟩
  unfold excludedItems
  omega

end Talmud.ExpansionLimitationExpansion
