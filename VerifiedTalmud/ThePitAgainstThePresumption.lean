import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoChallengesToEstablishedStatus
/-! 9a:11. Reuse the two premises of the Niddah 15b discussion. Here Rabbi Yehuda introduces the report. A contrary ruling matters only if the initial event is certain and subsequent removal is not. Keep the ruling clearing the priest fixed. The two answers respectively weaken the identification of what fell in and strengthen the premise that animals moved it. Together they exhaust the ways to block this formal objection. -/
namespace Talmud.ThePitAgainstThePresumption
open Catalog

def words : List String := ["ואין", "ספק", "מוציא", "מידי", "ודאי", "והתניא", "אמר", "ר'", "יהודה", "מעשה", "בשפחתו", "של", "מציק", "אחד", "ברימון", "שהטילה", "נפל", "לבור"]
def context9ap6 : List String := ["אמר", "רבא", "האי", "מאי", "בשלמא", "התם", "אימור", "הוה", "אימור", "לא", "הוה", "ואם", "תמצא", "לומר", "הוה", "אימור", "אכלתיה", "אבל", "הכא", "דודאי", "דחזינא", "דשקל", "מי", "יימר", "דאכלתיה", "הוי", "ספק", "וודאי", "ואין", "ספק", "מוציא", "מידי", "ודאי"]
def context9bp1 : List String := ["ובא", "כהן", "והציץ", "בו", "לידע", "אם", "זכר", "הוא", "אם", "נקבה", "היא", "ובא", "מעשה", "לפני", "חכמים", "וטיהרוהו", "מפני", "שחולדה", "וברדלס", "מצויין", "שם"]
def context9bp2 : List String := ["והא", "הכא", "דודאי", "הטילה", "וספק", "גררוהו", "וספק", "לא", "גררוהו", "ההיא", "שעתא", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי", "לא", "תימא", "שהטילה", "נפל", "לבור", "אלא", "אימא", "שהפילה", "כמין", "נפל", "לבור", "והוי", "ספק", "וספק"]
def context9bp4 : List String := ["ואיבעית", "אימא", "התם", "ודאי", "וודאי", "הוא", "כיון", "דחולדה", "וברדלס", "מצויין", "שם", "ודאי", "גררוהו", "בההיא", "שעתא", "נהי", "דשיורי", "משיירא", "מיגרר", "מיהת", "ודאי", "גררום", "בההיא", "שעתא", "(לישנא", "אחרינא", "נהי", "דודאי", "אכלום", "לא", "אמרינן", "ודאי", "גררוהו", "לחורייהו", "אמרינן)"]


open TwoChallengesToEstablishedStatus
def challenge (event moved cleared : Bool) := unresolved event moved && cleared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["יהודה", "מעשה"]) else
  if p = «rava» then decide ((context9ap6.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem parallel (e m c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (context9bp1.drop 11).take 5 = ["ובא", "מעשה", "לפני", "חכמים", "וטיהרוהו"] ∧
     (words.drop 0).take 5 = ["ואין", "ספק", "מוציא", "מידי", "ודאי"] ∧
     (words.drop 9).take 6 = ["מעשה", "בשפחתו", "של", "מציק", "אחד", "ברימון"]) ∧
    (challenge e m c = true ↔ e = true ∧ m = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> cases c <;> decide

theorem repairs (e m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context9bp2.drop 21).take 6 = ["אלא", "אימא", "שהפילה", "כמין", "נפל", "לבור"] ∧
     (context9bp4.drop 11).take 4 = ["ודאי", "גררוהו", "בההיא", "שעתא"] ∧
     (words.drop 15).take 3 = ["שהטילה", "נפל", "לבור"]) ∧
    (challenge e m true = false ↔ e = false ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

end Talmud.ThePitAgainstThePresumption
