import VerifiedTalmud.Catalog
/-! 35a:14–16. The flags record whether the mark is seen while the animal eats and whether it is seen when it opens its mouth. He holds that Rava only explains the mishna on uprooted inner teeth: they are a blemish because they are seen when the animal opens its mouth. -/
namespace Talmud.BlemishSeenWhenTheMouthOpens
open Catalog

def paragraph14 : List String := ["א\"ר", "יהודה", "מותר", "להטיל", "מום", "בבכור", "קודם", "שיצא", "לאויר", "העולם", "אמר", "רבא", "גדיא", "באודניה", "אימרא", "בשפוותיה", "איכא", "דאמרי", "אימרא", "נמי", "באודניה", "אימור", "דרך", "צדעיו", "נפק"]
def paragraph15 : List String := ["אמר", "רבא", "אכל", "ולא", "מיחזי", "פעי", "ומיחזי", "הוי", "מומא", "מאי", "קמ\"ל", "תנינא", "החוטין", "החיצונות", "שנפגמו", "ושנגממו", "הפנימיות", "שנעקרו", "מ\"ט", "לאו", "משום", "דכי", "פעי", "מיחזי"]
def paragraph16 : List String := ["אמר", "רב", "פפא", "רבא", "נמי", "טעמא", "דמתני'", "מפרש", "מאי", "טעמא", "נעקרו", "הוי", "מומא", "משום", "דכי", "פעי", "מיחזי:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev isBlemish (visibleWhenEating visibleWhenOpen : Bool) := visibleWhenEating || visibleWhenOpen

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["יהודה", "מותר", "להטיל"]) else
  if p = «rava» then decide ((words.drop 25).take 3 = ["אמר", "רבא", "אכל"]) else
  if p = «rav-pappa» then decide ((words.drop 49).take 4 = ["אמר", "רב", "פפא", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 27).take 7 = ["אכל", "ולא", "מיחזי", "פעי", "ומיחזי", "הוי", "מומא"]) ∧
    (isBlemish false true = true ∧ isBlemish false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 45).take 3 = ["משום", "דכי", "פעי"]) ∧
    (isBlemish false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BlemishSeenWhenTheMouthOpens
