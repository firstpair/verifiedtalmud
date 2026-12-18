import VerifiedTalmud.Catalog
/-! 26b:13. Rabbi Yosei ben Shaul asks Rabbi Yehuda HaNasi at 26b:12–13. The answer treats an afterbirth tied to a bird form as impossible. The baraita includes birds among the forms whose afterbirth may be tied to them. The refutation is concluded at 27a:1. Apply the baraita to any of the three kinds of form. A tied afterbirth is attributed to the form that was discharged. -/
namespace Talmud.TheTiedAfterbirthQuestion
open Catalog

def words : List String := ["קשורה", "בו", "מהו", "אמר", "ליה", "דבר", "שאינו", "שאלת", "איתיביה", "המפלת", "מין", "בהמה", "חיה", "ועוף", "ושליא", "עמהן", "בזמן", "שהשליא", "קשורה", "עמהן", "אין", "חוששין", "לולד", "אחר", "אין", "שליא", "קשורה", "עמהן", "חוששין", "לולד", "אחר", "הריני", "מטיל", "עליהן"]

def context26bp12 : List String := ["בעא", "מיניה", "רבי", "יוסי", "בן", "שאול", "מרבי", "המפלת", "דמות", "עורב", "ושליא", "מהו", "אמר", "ליה", "אין", "תולין", "אלא", "בדבר", "שיש", "במינו", "שליא"]
abbrev possible2150 (bird tied : Bool) := !(bird && tied)
abbrev concern2150 (tied : Bool) := !tied
def inPassage (p : Person) : Bool :=
  if p = «rebbi-yossi-b-shaul» then decide ((context26bp12.drop 2).take 4 = ["רבי", "יוסי", "בן", "שאול"]) else
  if p = «rabi» then decide ((context26bp12.drop 6).take 1 = ["מרבי"]) else
  false

theorem textualCase (b t : Bool) :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 8 = ["קשורה", "בו", "מהו", "אמר", "ליה", "דבר", "שאינו", "שאלת"] ∧
     (words.drop 9).take 7 = ["המפלת", "מין", "בהמה", "חיה", "ועוף", "ושליא", "עמהן"]) ∧
    (possible2150 b t = false ↔ b = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 8 = ["בזמן", "שהשליא", "קשורה", "עמהן", "אין", "חוששין", "לולד", "אחר"] ∧
     (words.drop 24).take 7 = ["אין", "שליא", "קשורה", "עמהן", "חוששין", "לולד", "אחר"]) ∧
    (concern2150 t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheTiedAfterbirthQuestion
