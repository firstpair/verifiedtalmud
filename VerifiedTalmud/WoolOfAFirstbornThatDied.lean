import VerifiedTalmud.Catalog
/-! 26a:6–8. The flags record that the firstborn was slaughtered rather than dying and the view of Akavya ben Mahalalel. Akavya permits the wool that was shed and then the animal slaughtered; the Rabbis forbid it. -/
namespace Talmud.WoolOfAFirstbornThatDied
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "לא", "דכולי", "עלמא", "אי", "התירו", "מומחה", "אין", "אי", "לא", "התירו", "לא", "ושלש", "מחלוקת", "בדבר", "דת\"ק", "סבר", "פליגי", "במת", "והוא", "הדין", "לשחטו", "והאי", "דקמיפלגי", "במת", "להודיעך", "כחו", "דעקביא"]
def paragraph7 : List String := ["ור'", "יהודה", "סבר", "במת", "דברי", "הכל", "אסור", "כי", "פליגי", "בשחטו", "ואתא", "ר'", "יוסי", "למימר", "בשחטו", "דברי", "הכל", "מותר", "כי", "פליגי", "במת"]
def paragraph8 : List String := ["אמר", "רב", "נחמן", "הלכה", "כרבי", "יהודה", "הואיל", "ותנן", "בבחירתא", "כוותיה", "דתנן", "שער", "בכור", "בעל", "מום", "שנשר", "והניחו", "בחלון", "ואחר", "כך", "שחטו", "עקביא", "בן", "מהללאל", "מתיר", "וחכמים", "אוסרין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev woolPermitted (slaughtered akavyaView : Bool) := slaughtered && akavyaView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "לא", "דכולי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 4 = ["ור'", "יהודה", "סבר", "במת"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 39).take 4 = ["ואתא", "ר'", "יוסי", "למימר"]) else
  if p = «akavyah-b-mahalalel» then decide ((words.drop 71).take 4 = ["עקביא", "בן", "מהללאל", "מתיר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 50).take 4 = ["אמר", "רב", "נחמן", "הלכה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «akavyah-b-mahalalel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 29).take 7 = ["ור'", "יהודה", "סבר", "במת", "דברי", "הכל", "אסור"]) ∧
    (woolPermitted false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «akavyah-b-mahalalel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 68).take 9 = ["ואחר", "כך", "שחטו", "עקביא", "בן", "מהללאל", "מתיר", "וחכמים", "אוסרין"]) ∧
    (woolPermitted true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WoolOfAFirstbornThatDied
