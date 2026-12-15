import VerifiedTalmud.Catalog
/-! 67a:11–13. From “their camps”, Rabbi Yehuda gives one camp to the zav and another to one impure from a corpse: two camps. He is the Tanna Rabbi Yehuda bar Ilai. Rabbi Shimon (bar Yoḥai) derives a second camp for the zav and a third for the leper. -/
namespace Talmud.ThreeCampsForTheImpure
open Catalog

def paragraph11 : List String := ["תנאי", "היא", "דתניא", "בדד", "ישב", "לבדו", "ישב", "שלא", "יהו", "טמאין", "אחרים", "יושבין", "עמו", "יכול", "יהו", "זבין", "וטמאי", "מתים", "משתלחין", "למחנה", "אחת", "תלמוד", "לומר", "(במדבר", "ה,", "ג)", "ולא", "יטמאו", "את", "מחניהם", "ליתן", "מחנה", "לזה", "ומחנה", "לזה", "דברי", "רבי", "יהודה"]
def paragraph12 : List String := ["ר\"ש", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(במדבר", "ה,", "ב)", "וישלחו", "מן", "המחנה", "כל", "צרוע", "וכל", "זב", "וכל", "טמא", "לנפש", "יאמר", "טמאי", "מת", "ואל", "יאמר", "טמאי", "זב", "ואני", "אומר", "טמאי", "מתים", "משתלחין", "זבין", "לא", "כ\"ש", "למה", "נאמר", "זב", "ליתן", "לו", "מחנה", "שניה"]
def paragraph13 : List String := ["ויאמר", "זב", "ואל", "יאמר", "מצורע", "ואני", "אומר", "זבין", "משתלחין", "מצורעין", "לא", "כל", "שכן", "למה", "נאמר", "מצורע", "ליתן", "לו", "מחנה", "שלישית", "כשהוא", "אומר", "בדד", "ישב", "הכתוב", "נתקו", "לעשה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev campsFor (rabbiYehuda : Bool) : Nat := if rabbiYehuda then 2 else 3
abbrev sentOut (zav corpse : Bool) : Bool := zav || corpse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 38).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 8 = ["ליתן", "מחנה", "לזה", "ומחנה", "לזה", "דברי", "רבי", "יהודה"]) ∧
    (campsFor true = n → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [campsFor] at h
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 96).take 4 = ["ליתן", "לו", "מחנה", "שלישית"]) ∧
    (campsFor false = n → n = 3) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [campsFor] at h
  omega

end Talmud.ThreeCampsForTheImpure
