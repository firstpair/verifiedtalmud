import VerifiedTalmud.Catalog
/-! 122b:4–5. The first flag marks a skin listed as having the status of flesh; the second marks a listing that Rabbi Yoḥanan treats as a single opinion. His answer holds whatever the listing. Reish Lakish cites the list of skins that count as flesh. Rabbi Yoḥanan answers that he teaches that list as one tanna’s view, against the majority. -/
namespace Talmud.HeadSkinOfTenderCalfSingular
open Catalog

def paragraph4 : List String := ["בעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן", "עור", "הראש", "של", "עגל", "הרך", "מהו", "שיטמא", "אמר", "ליה", "אינו", "מטמא"]
def paragraph5 : List String := ["אמר", "ליה", "לימדתנו", "רבינו", "אלו", "שעורותיהן", "כבשרן", "ועור", "הראש", "של", "עגל", "הרך", "א\"ל", "אל", "תקניטני", "בלשון", "יחיד", "אני", "שונה", "אותה"]

def words : List String := paragraph4 ++ paragraph5
abbrev imparts (listedLikeFlesh singularView : Bool) : Bool := listedLikeFlesh && !singularView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 11 = ["עור", "הראש", "של", "עגל", "הרך", "מהו", "שיטמא", "אמר", "ליה", "אינו", "מטמא"]) ∧
    (imparts l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 8 = ["אלו", "שעורותיהן", "כבשרן", "ועור", "הראש", "של", "עגל", "הרך"] ∧
     (words.drop 32).take 5 = ["בלשון", "יחיד", "אני", "שונה", "אותה"]) ∧
    (imparts true false = true ∧ imparts true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeadSkinOfTenderCalfSingular
