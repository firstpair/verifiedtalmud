import VerifiedTalmud.Catalog
/-! 25b:5–6. Reish Lakish accepted testimony that the man divided terumah at the granaries. The flags mark that testimony and the existence of granaries. Rabbi Elazar: then where there is no granary, would priesthood cease? He had heard the same objection from Rabbi Yoḥanan (“bar Nappaḥa”) and repeated it without citing him. Reish Lakish is the one who raised the man to priesthood on that testimony. -/
namespace Talmud.PriesthoodByTheGranaries
open Catalog

def paragraph5 : List String := ["ההוא", "דאתא", "לקמיה", "דריש", "לקיש", "אמר", "ליה", "מוחזקני", "בזה", "שהוא", "כהן", "א\"ל", "מה", "ראית", "[א\"ל]", "שקרא", "ראשון", "בבית", "הכנסת", "א\"ל", "ראיתיו", "שחילק", "על", "הגרנות", "אמר", "לו", "ר'", "אלעזר", "ואם", "אין", "שם", "גורן", "בטלה", "כהונה"]
def paragraph6 : List String := ["זימנין", "הוו", "יתבי", "קמיה", "דר'", "יוחנן", "אתא", "כי", "הא", "מעשה", "לקמיה", "א\"ל", "ריש", "לקיש", "ראיתיו", "שחילק", "על", "הגורן", "א\"ל", "ר'", "יוחנן", "ואם", "אין", "שם", "גורן", "בטלה", "כהונה", "הדר", "חזייה", "לר\"א", "בישות", "אמר", "שמעת", "מילי", "דבר", "נפחא", "ולא", "אמרת", "לן", "משמיה"]

def words : List String := paragraph5 ++ paragraph6
abbrev priestlyByGranary (sawDividing granaryExists : Bool) : Bool := sawDividing && granaryExists
abbrev raises (p : Person) : Bool := if p = «rabbi-shimon-b-lakish» then true else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["דריש", "לקיש"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 26).take 3 = ["ר'", "אלעזר", "ואם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 3 = ["דר'", "יוחנן", "אתא"]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 14 = ["ראיתיו", "שחילק", "על", "הגרנות", "אמר", "לו", "ר'", "אלעזר", "ואם", "אין", "שם", "גורן", "בטלה", "כהונה"]) ∧
    (priestlyByGranary s g = true ↔ (s = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 65).take 9 = ["אמר", "שמעת", "מילי", "דבר", "נפחא", "ולא", "אמרת", "לן", "משמיה"]) ∧
    (raises «rabbi-shimon-b-lakish» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriesthoodByTheGranaries
