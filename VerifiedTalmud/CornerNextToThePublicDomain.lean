import VerifiedTalmud.Catalog
/-! 7a:3. The first flag marks a corner beside the public domain, the second that its use is inconvenient. Rav Dimi reports it in Rabbi Yoḥanan’s name. The flags are as before. Because using it is inconvenient it counts as a karmelit, not as public domain. -/
namespace Talmud.CornerNextToThePublicDomain
open Catalog

def words : List String := ["והכרמלית", "אטו", "כולהו", "נמי", "לאו", "כרמלית", "נינהו", "כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "לא", "נצרכה", "אלא", "לקרן", "זוית", "הסמוכה", "לרה\"ר", "דאע\"ג", "דזימנין", "דדחקי", "ביה", "רבים", "ועיילי", "לגוה", "כיון", "דלא", "ניחא", "תשמישתיה", "כי", "כרמלית", "דמי"]

abbrev isKarmelit (cornerNearPublic inconvenient : Bool) : Bool := cornerNearPublic && inconvenient

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 9).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 7 = ["לא", "נצרכה", "אלא", "לקרן", "זוית", "הסמוכה", "לרה\"ר"]) ∧
    (isKarmelit true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 7 = ["כיון", "דלא", "ניחא", "תשמישתיה", "כי", "כרמלית", "דמי"]) ∧
    (isKarmelit true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.CornerNextToThePublicDomain
