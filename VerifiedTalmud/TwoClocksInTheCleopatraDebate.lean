import VerifiedTalmud.Catalog
/-! 30b:12–14. Rabbi Yishmael appeals to custody, which the Rabbis question. Count completed days. A forty-day delay would eliminate the forty-day difference between examinations. Abaye reports matching signs. Even holding that observation fixed, the undelayed and delayed timelines assign different elapsed times at the later examination. This models the textual dispute only. -/
namespace Talmud.TwoClocksInTheCleopatraDebate
open Catalog

def paragraph12 : List String := ["מאי", "טעמא", "הך", "דנקבה", "אייתרה", "ארבעין", "יומין", "והדר", "איעבר"]
def paragraph13 : List String := ["ורבי", "ישמעאל", "לשומר", "מסרינהו", "ורבנן", "אין", "אפוטרופוס", "לעריות", "אימא", "שומר", "גופיה", "בא", "עליה"]
def paragraph14 : List String := ["ודילמא", "אי", "קרעוהו", "להך", "דנקבה", "בארבעין", "וחד", "הוה", "משתכחא", "כזכר", "אמר", "אביי", "בסימניהון", "שוין"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev age1285 (day delay : Nat) := day - delay
abbrev observations1285 (firstSigns laterSigns : Nat) := firstSigns = laterSigns

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 10).take 1 = ["ישמעאל"]) else
  if p = «abaye» then decide ((words.drop 33).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["אייתרה", "ארבעין", "יומין", "והדר", "איעבר"] ∧
     (words.drop 11).take 2 = ["לשומר", "מסרינהו"] ∧
     (words.drop 17).take 5 = ["אימא", "שומר", "גופיה", "בא", "עליה"]) ∧
    (age1285 (d + 40) 40 = age1285 d 0) := by
  refine ⟨by decide, ?_⟩
  unfold age1285
  omega

theorem consequence (a b d : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 5 = ["בארבעין", "וחד", "הוה", "משתכחא", "כזכר"] ∧
     (words.drop 32).take 4 = ["אמר", "אביי", "בסימניהון", "שוין"]) ∧
    (observations1285 a b → (a = b ∧ age1285 (d + 40) 0 = age1285 (d + 40) 40 + 40)) := by
  refine ⟨by decide, ?_⟩
  unfold observations1285 age1285
  omega

end Talmud.TwoClocksInTheCleopatraDebate
