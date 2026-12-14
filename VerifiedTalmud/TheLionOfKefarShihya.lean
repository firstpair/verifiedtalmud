import VerifiedTalmud.Catalog
/-! 122b:3–4. The flags mark hanging from an olive branch and tearing it off. The man did so and drove the troop back; the witness told Rabbi Tarfon of it. The flags mark the name the witness gave, confirmed as the man’s own, Yoḥanan son of Rabbi Yonatan, the Lion of Kefar Shiḥya, and his later death. Rabbi Tarfon permitted her. The catalog entry spells his town as in the Jerusalem Talmud. -/
namespace Talmud.TheLionOfKefarShihya
open Catalog

def paragraph3 : List String := ["תנו", "רבנן", "מעשה", "באדם", "אחד", "שבא", "להעיד", "על", "האשה", "לפני", "רבי", "טרפון", "אמר", "לו", "בני", "היאך", "אתה", "יודע", "בעדות", "אשה", "זו", "אמר", "אני", "והוא", "היינו", "הולכים", "בדרך", "ורדף", "אחרינו", "גייס", "ונתלה", "בייחור", "של", "זית", "ופשחו", "והחזיר", "את", "הגייס", "לאחוריו"]
def paragraph4 : List String := ["אמרתי", "לו", "אריה", "יישר", "כחך", "אמר", "לי", "מנין", "אתה", "יודע", "שאריה", "שמי", "כך", "קורין", "אותי", "בעירי", "יוחנן", "ברבי", "יהונתן", "אריה", "דמכפר", "שיחיא", "לימים", "חלה", "ומת", "והשיא", "רבי", "טרפון", "את", "אשתו"]

def words : List String := paragraph3 ++ paragraph4
abbrev escaped (hungOnBranch toreIt : Bool) := hungOnBranch && toreIt
abbrev mayRemarry (nameConfirmed diedLater : Bool) := nameConfirmed && diedLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 10).take 2 = ["רבי", "טרפון"]) else
  if p = «johanan-b-jonathan-the-lion-from-kefar-shihla» then decide ((words.drop 55).take 3 = ["יוחנן", "ברבי", "יהונתן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «johanan-b-jonathan-the-lion-from-kefar-shihla» = true ∧
     (words.drop 30).take 9 = ["ונתלה", "בייחור", "של", "זית", "ופשחו", "והחזיר", "את", "הגייס", "לאחוריו"]) ∧
    (escaped true true = true ∧ escaped false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «johanan-b-jonathan-the-lion-from-kefar-shihla» = true ∧
     (words.drop 64).take 5 = ["והשיא", "רבי", "טרפון", "את", "אשתו"]) ∧
    (mayRemarry true true = true ∧ mayRemarry n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheLionOfKefarShihya
