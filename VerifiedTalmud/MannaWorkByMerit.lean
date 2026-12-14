import VerifiedTalmud.Catalog
/-! 75a:17–18. Work needed: 0 for the righteous, who found bread; 1 for the intermediate, who found cakes; 2 for the wicked, who had to grind. Rav Yehuda in Rav’s name, or Rabbi Ḥama bar Rabbi Ḥanina, both named in the alternative attribution: women’s cosmetics, pounded in a mortar, fell with the manna. -/
namespace Talmud.MannaWorkByMerit
open Catalog

def paragraph17 : List String := ["כתיב", "לחם", "וכתיב", "עוגות", "וכתיב", "וטחנו", "הא", "כיצד", "צדיקים", "לחם", "בינונים", "עוגות", "רשעים", "טחנו", "בריחים"]
def paragraph18 : List String := ["(במדבר", "יא,", "ח)", "או", "דכו", "במדוכה", "א\"ר", "יהודה", "אמר", "רב", "ואיתימא", "ר'", "חמא", "בר'", "חנינא", "מלמד", "שירד", "להם", "לישראל", "עם", "המן", "תכשיטי", "נשים", "דבר", "שנידוך", "במדוכה", "(במדבר", "יא,", "ח)", "ובשלו", "בפרור", "א\"ר", "חמא", "מלמד", "שירד", "להם", "לישראל", "עם", "המן", "ציקי", "קדירה"]

def words : List String := paragraph17 ++ paragraph18
abbrev labor (righteous wicked : Bool) : Nat := if righteous then 0 else if wicked then 2 else 1
abbrev fellWithManna (jewelry pounded : Bool) := jewelry && pounded

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 21).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rav» then decide ((words.drop 23).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 26).take 4 = ["ר'", "חמא", "בר'", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 8).take 7 = ["צדיקים", "לחם", "בינונים", "עוגות", "רשעים", "טחנו", "בריחים"]) ∧
    (labor true false = 0 ∧ labor false false = 1 ∧ labor false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 30).take 8 = ["מלמד", "שירד", "להם", "לישראל", "עם", "המן", "תכשיטי", "נשים"]) ∧
    (fellWithManna true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MannaWorkByMerit
