import VerifiedTalmud.Catalog
/-! 27b:11–12. The first flag marks the Hallel mode, where the people answer after the leader; the second marks a response after every phrase. The first flag marks the Shema mode and the second the Hallel mode, which Rabbi Neḥemya rejects. The English of the following paragraphs is shifted by one because of the chapter-closing line. -/
namespace Talmud.SongLikeHallelOrLikeShema
open Catalog

def paragraph11 : List String := ["בו", "ביום", "דרש", "רבי", "עקיבא", "(שמות", "טו,", "א)", "אז", "ישיר", "משה", "ובני", "ישראל", "את", "השירה", "הזאת", "לה'", "ויאמרו", "לאמר", "שאין", "ת\"ל", "לאמר", "ומה", "ת\"ל", "לאמר", "מלמד", "שהיו", "ישראל", "עונין", "שירה", "אחריו", "של", "משה", "על", "כל", "דבר", "ודבר", "כקוראין", "את", "הלל", "(אשירה", "לה'", "כי", "גאה", "גאה)", "לכך", "נאמר", "לאמר"]
def paragraph12 : List String := ["רבי", "נחמיה", "אומר", "כקורין", "את", "שמע", "ולא", "כקורין", "את", "הלל"]

def words : List String := paragraph11 ++ paragraph12
abbrev respondsAfter (likeHallel everyPhrase : Bool) := likeHallel && everyPhrase
abbrev inUnison (likeShema likeHallel : Bool) := likeShema && !likeHallel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 3 = ["דרש", "רבי", "עקיבא"]) else
  if p = «moses» then decide ((words.drop 30).take 3 = ["אחריו", "של", "משה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 48).take 3 = ["רבי", "נחמיה", "אומר"]) else
  false

theorem textualCase (h e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 26).take 11 = ["שהיו", "ישראל", "עונין", "שירה", "אחריו", "של", "משה", "על", "כל", "דבר", "ודבר"]) ∧
    (respondsAfter h e = true ↔ (h = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 51).take 7 = ["כקורין", "את", "שמע", "ולא", "כקורין", "את", "הלל"]) ∧
    (inUnison s true = false ∧ (inUnison s h = true ↔ (s = true ∧ h = false))) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.SongLikeHallelOrLikeShema
