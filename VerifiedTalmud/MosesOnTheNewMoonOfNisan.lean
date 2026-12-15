import VerifiedTalmud.Catalog
/-! 6b:2–3. The first flag marks that Moses was speaking about Passover, the second that the second Pesaḥ is a related matter. Once speaking about Passover he finished all its matters, so the warning a month ahead proves no rule. He is taken to be the Tanna Rabban Shimon ben Gamliel of the Mishnah. The first flag marks that Moses stood on the New Moon of Nisan, the second that he warned about the Pesaḥ; with both, the laws are taught two weeks ahead. -/
namespace Talmud.MosesOnTheNewMoonOfNisan
open Catalog

def paragraph2 : List String := ["ור'", "שמעון", "בן", "גמליאל", "אמר", "לך", "איידי", "דאיירי", "במילי", "דפסחא", "מסיק", "להו", "לכל", "מילי", "דפסחא"]
def paragraph3 : List String := ["מאי", "טעמא", "דרשב\"ג", "שהרי", "משה", "עומד", "בראש", "החדש", "ומזהיר", "על", "הפסח", "שנאמר", "(שמות", "יב,", "ב)", "החדש", "הזה", "לכם", "ראש", "חדשים", "וכתיב", "דברו", "אל", "כל", "עדת", "ישראל", "לאמר", "בעשור", "לחדש", "הזה", "ויקחו", "להם", "איש", "שה", "לבית", "אבות", "וגו'"]

def words : List String := paragraph2 ++ paragraph3
abbrev finishesTopic (speakingOfPesach relatedMatter : Bool) : Bool := speakingOfPesach && relatedMatter
abbrev twoWeeks (standsOnNewMoon warnsOfPesach : Bool) : Bool := standsOnNewMoon && warnsOfPesach

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 4 = ["ור'", "שמעון", "בן", "גמליאל"]) else
  if p = «moses» then decide ((words.drop 19).take 1 = ["משה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 6).take 9 = ["איידי", "דאיירי", "במילי", "דפסחא", "מסיק", "להו", "לכל", "מילי", "דפסחא"]) ∧
    (finishesTopic true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 18).take 8 = ["שהרי", "משה", "עומד", "בראש", "החדש", "ומזהיר", "על", "הפסח"]) ∧
    (twoWeeks true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MosesOnTheNewMoonOfNisan
