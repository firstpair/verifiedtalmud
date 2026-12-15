import VerifiedTalmud.Catalog
/-! 82b:2–3. Rabbi Shimon (written ר"ש in a baraita, the project convention for shimon-bar-yochai) learns that a disqualified sin-offering is burned in the holy place. The first flag marks a sin-offering, the second another offering of the most sacred order. The word “any” adds them: a disqualified offering of the most sacred order is burned whether or not it is a sin-offering. -/
namespace Talmud.BurningInTheHolyPlace
open Catalog

def paragraph2 : List String := ["נפקא", "לן", "מדר\"ש", "דתניא", "ר\"ש", "אומר", "(ויקרא", "ו,", "כג)", "בקדש", "באש", "תשרף", "לימד", "על", "חטאת", "ששריפתה", "בקודש"]
def paragraph3 : List String := ["אין", "לי", "אלא", "זו", "בלבד", "שאר", "פסולי", "קדשי", "קדשים", "ואימורי", "קדשים", "קלים", "מנין", "ת\"ל", "(וכל)", "בקדש", "באש", "תשרף"]

def words : List String := paragraph2 ++ paragraph3
abbrev burned (sinOffering mostSacred : Bool) : Bool := sinOffering || mostSacred

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 3 = ["דתניא", "ר\"ש", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["לימד", "על", "חטאת", "ששריפתה", "בקודש"]) ∧
    (burned true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 4 = ["שאר", "פסולי", "קדשי", "קדשים"]) ∧
    (burned s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BurningInTheHolyPlace
