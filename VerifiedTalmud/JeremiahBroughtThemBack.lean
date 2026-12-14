import VerifiedTalmud.Catalog
/-! 33a:5–7. The first flag marks the tribes in the land, the second that they were brought back. The Jubilee lapsed when the tribes were exiled; a prophet would not foretell its ceasing unless it had been restored. Role 1 is bringing the tribes back, role 2 reigning over them, as the verse placing Josiah at Bethel shows. -/
namespace Talmud.JeremiahBroughtThemBack
open Catalog

def paragraph5 : List String := ["אלא", "אמר", "ר'", "יוחנן", "ירמיה", "החזירן", "ויאשיה", "בן", "אמון", "מלך", "עליהן", "ומנא", "לן", "דהדור", "דכתיב", "(יחזקאל", "ז,", "יג)", "כי", "המוכר", "אל", "הממכר", "לא", "ישוב", "אפשר", "יובל", "בטל", "ונביא", "מתנבא", "עליו", "שיבטל", "אלא", "מלמד", "שהחזירן", "ירמיה"]
def paragraph6 : List String := ["ומנלן", "דיאשיה", "מלך", "עליהן", "דכתיב", "(מלכים", "ב", "כג,", "יז)", "ויאמר", "מה", "הציון", "הלז", "אשר", "אני", "רואה", "ויאמרו", "אליו", "אנשי", "העיר", "הקבר", "איש", "האלהים", "אשר", "בא", "מיהודה", "ויקרא", "את", "הדברים", "על", "המזבח", "בית", "אל"]
def paragraph7 : List String := ["וכי", "מה", "טיבו", "של", "יאשיהו", "בבית", "אל", "אלא", "כשהחזירן", "ירמיהו", "יאשיהו", "מלך", "עליהם", "רב", "נחמן", "בר", "יצחק", "אמר", "מהכא", "(הושע", "ו,", "יא)", "גם", "יהודה", "שת", "קציר", "לך", "בשובי", "שבות", "עמי:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev jubileeInForce (tribesInLand broughtBack : Bool) : Bool := tribesInLand || broughtBack
abbrev roleOf (p : Person) : Nat := if p = «jeremiah» then 1 else if p = «josiah» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 4 = ["אמר", "ר'", "יוחנן", "ירמיה"]) else
  if p = «jeremiah» then decide ((words.drop 4).take 2 = ["ירמיה", "החזירן"]) else
  if p = «josiah» then decide ((words.drop 6).take 3 = ["ויאשיה", "בן", "אמון"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 81).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «josiah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 24).take 7 = ["אפשר", "יובל", "בטל", "ונביא", "מתנבא", "עליו", "שיבטל"]) ∧
    (jubileeInForce false true = true ∧ jubileeInForce false false = false ∧ jubileeInForce true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «josiah» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 75).take 6 = ["אלא", "כשהחזירן", "ירמיהו", "יאשיהו", "מלך", "עליהם"]) ∧
    (roleOf «jeremiah» = 1 ∧ roleOf «josiah» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JeremiahBroughtThemBack
