import VerifiedTalmud.Catalog
/-! 17a:19–20. The flag selects Rabbi Oshaya’s view: it is like consecrating wood and stones, so it may be redeemed; on the other view it is sanctified until death. The mishna forbids redemption only when the animal became tereifa after consecration, implying an animal that was tereifa from the outset may be redeemed. -/
namespace Talmud.ConsecratingATereifa
open Catalog

def paragraph19 : List String := ["אלא", "אימא", "עושה", "קדושה", "(למיתה", "כסבור", "מותר", "להקדיש", "בעלי", "מומין", "לגבי", "מזבח", "גבי", "תמורה", "קדיש", "גבי", "קדשים", "לא", "קדיש)", "למות", "ור'", "אושעיא", "אומר", "אינה", "אלא", "כמקדיש", "עצים", "ואבנים", "בלבד"]
def paragraph20 : List String := ["תנן", "כל", "הקדשים", "שנעשו", "טרפה", "אין", "פודין", "אותן", "לפי", "שאין", "פודין", "הקדשים", "להאכילן", "לכלבים", "טעמא", "שנעשו", "הא", "היו", "מעיקרא", "פודין", "אותן", "דלמא", "האי", "תנא", "סבר", "כל", "היכא", "דלא", "חזי", "לגופה", "לא", "נחתא", "לה", "קדושת", "הגוף"]

def words : List String := paragraph19 ++ paragraph20
abbrev redeemable2356 (oshaya : Bool) : Bool := oshaya
abbrev redeemedAfter2356 (becameLater : Bool) : Bool := !becameLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 20).take 3 = ["ור'", "אושעיא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 20).take 9 = ["ור'", "אושעיא", "אומר", "אינה", "אלא", "כמקדיש", "עצים", "ואבנים", "בלבד"]) ∧
    (redeemable2356 true = true ∧ redeemable2356 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 43).take 7 = ["טעמא", "שנעשו", "הא", "היו", "מעיקרא", "פודין", "אותן"]) ∧
    (redeemedAfter2356 true = false ∧ redeemedAfter2356 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratingATereifa
