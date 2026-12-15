import VerifiedTalmud.Catalog
/-! 5a:1–2. The Divine Presence never descended below ten handbreadths and Moses and Elijah never ascended above them: the heavens are the Lord’s and the earth is given to people. Heights are in handbreadths. Rabbi Yosei is the tanna Rabbi Yosei ben Ḥalafta. He descended to a point above ten handbreadths. -/
namespace Talmud.PresenceAboveTenHandbreadths
open Catalog

def paragraph1 : List String := ["ותניא", "ר'", "יוסי", "אומר", "מעולם", "לא", "ירדה", "שכינה", "למטה", "ולא", "עלו", "משה", "ואליהו", "למרום", "שנאמר", "(תהלים", "קטו,", "טז)", "השמים", "שמים", "לה'", "והארץ", "נתן", "לבני", "אדם"]
def paragraph2 : List String := ["ולא", "ירדה", "שכינה", "למטה", "והכתיב", "(שמות", "יט,", "כ)", "וירד", "ה'", "על", "הר", "סיני", "למעלה", "מעשרה", "טפחים", "והכתיב", "(זכריה", "יד,", "ד)", "ועמדו", "רגליו", "ביום", "ההוא", "על", "הר", "הזיתים", "למעלה", "מעשרה", "טפחים"]

def words : List String := paragraph1 ++ paragraph2
abbrev divineRealm (divine : Bool) (height : Nat) : Bool := if divine then height ≥ 10 else height < 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 5 = ["מעולם", "לא", "ירדה", "שכינה", "למטה"]) ∧
    (divineRealm true 10 = true ∧ divineRealm true 9 = false ∧ divineRealm false 9 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 8 = ["וירד", "ה'", "על", "הר", "סיני", "למעלה", "מעשרה", "טפחים"]) ∧
    (divineRealm true 11 = true ∧ divineRealm false 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresenceAboveTenHandbreadths
