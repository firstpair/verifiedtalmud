import VerifiedTalmud.Catalog
/-! 43a:10–11. The flag marks a donation by the women. Without it the public funds supply it. Rav Sheshet dismisses the question of Rav Aḥa bar Huna, who answers that this one did speak in court. The question remains. -/
namespace Talmud.WineForTheCondemned
open Catalog

def paragraph10 : List String := ["ותו", "הא", "דאמר", "ר'", "חייא", "בר", "רב", "אשי", "אמר", "רב", "חסדא", "היוצא", "ליהרג", "משקין", "אותו", "קורט", "של", "לבונה", "בכוס", "של", "יין", "כדי", "שתטרף", "דעתו", "שנאמר", "(משלי", "לא,", "ו)", "תנו", "שכר", "לאובד", "ויין", "למרי", "נפש", "ותניא", "נשים", "יקרות", "שבירושלים", "היו", "מתנדבות", "ומביאות", "אותן", "לא", "התנדבו", "נשים", "יקרות", "משל", "מי", "הא", "ודאי", "מסתברא", "משל", "צבור", "כיון", "דכתיב", "תנו", "מדידהו"]
def paragraph11 : List String := ["בעא", "מיניה", "רב", "אחא", "בר", "הונא", "מרב", "ששת", "אמר", "אחד", "מן", "התלמידים", "יש", "לי", "ללמד", "עליו", "זכות", "ונשתתק", "מהו", "מנפח", "רב", "ששת", "בידיה", "נשתתק", "אפילו", "אחד", "בסוף", "העולם", "נמי", "התם", "לא", "קאמר", "הכא", "קאמר", "מאי"]

def words : List String := paragraph10 ++ paragraph11
abbrev fromPublic (womenDonated : Bool) := !womenDonated
abbrev counted (spokeHere : Bool) := spokeHere

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 4).take 4 = ["חייא", "בר", "רב", "אשי"]) else
  if p = «rav-chisda» then decide ((words.drop 8).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 60).take 3 = ["אחא", "בר", "הונא"]) else
  if p = «rav-sheshet» then decide ((words.drop 63).take 2 = ["מרב", "ששת"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 42).take 6 = ["לא", "התנדבו", "נשים", "יקרות", "משל", "מי"]) ∧
    (fromPublic w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 86).take 5 = ["התם", "לא", "קאמר", "הכא", "קאמר"]) ∧
    (counted s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WineForTheCondemned
