import VerifiedTalmud.Catalog
/-! 16b:1–4. Restrict the comparison to the Shema cases. The second flag indicates that the distraction itself arises from a commandment. List transmitter, source and book reference in distinct roles. -/
namespace Talmud.GroomAndMournerInTheDistractionArgument
open Catalog

def paragraph1 : List String := ["אי", "הכי", "מאי", "איריא", "הכונס", "את", "הבתולה", "אפי'", "כונס", "את", "האלמנה", "נמי"]
def paragraph2 : List String := ["הכא", "טריד", "והכא", "לא", "טריד"]
def paragraph3 : List String := ["אי", "משום", "טרדא", "אפילו", "טבעה", "ספינתו", "בים", "נמי", "אלמה", "אמר", "רבי", "אבא", "בר", "זבדא", "אמר", "רב", "אבל", "חייב", "בכל", "מצות", "האמורות", "בתורה", "חוץ", "מן", "התפילין", "שהרי", "נאמר", "בהן", "פאר", "שנאמר", "(יחזקאל", "כד,", "יז)", "פארך", "חבוש", "עליך", "וגו'"]
def paragraph4 : List String := ["אמרי", "התם", "טרדא", "דרשות", "הכא", "טרדא", "דמצוה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev exemption (occupied mitzva : Bool) := occupied && mitzva
abbrev report := [«rebbi-abba-b-zavida»,«rav»,«ezekiel»]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 27).take 4 = ["רבי", "אבא", "בר", "זבדא"]) else
  if p = «rav» then decide ((words.drop 32).take 1 = ["רב"]) else
  if p = «ezekiel» then decide ((words.drop 47).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 12).take 5 = ["הכא", "טריד", "והכא", "לא", "טריד"] ∧
     (words.drop 55).take 6 = ["התם", "טרדא", "דרשות", "הכא", "טרדא", "דמצוה:"]) ∧
    (exemption true m ≠ exemption false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 26).take 7 = ["אמר", "רבי", "אבא", "בר", "זבדא", "אמר", "רב"] ∧
     (words.drop 39).take 3 = ["חוץ", "מן", "התפילין"] ∧
     (words.drop 47).take 3 = ["(יחזקאל", "כד,", "יז)"]) ∧
    (report.take 2 = [«rebbi-abba-b-zavida»,«rav»] ∧ report.getLast? = some «ezekiel» ∧ «rebbi-abba-b-zavida» ≠ «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GroomAndMournerInTheDistractionArgument
