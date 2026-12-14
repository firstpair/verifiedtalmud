import VerifiedTalmud.Catalog
/-! 106a:5–6. The first flag marks a nation that puts itself between the lion and the lioness, the second the time when God redeems His children. The first flag marks the conquests up to Assyria, the second a conquered people. Up to Assyria they kill; from there on they enslave. The bracketed statement of Rabbi Shimon ben Lakish is written by abbreviation and left unnamed. -/
namespace Talmud.BalaamsWoeAndTheLegionFromKittim
open Catalog

def paragraph5 : List String := ["(במדבר", "כד,", "כג)", "וישא", "משלו", "ויאמר", "אוי", "מי", "יחיה", "משמו", "אל", "(אמר", "רשב\"ל", "אוי", "מי", "שמחיה", "עצמו", "בשם", "אל)", "א\"ר", "יוחנן", "אוי", "לה", "לאומה", "שתמצא", "בשעה", "שהקב\"ה", "עושה", "פדיון", "לבניו", "מי", "מטיל", "כסותו", "בין", "לביא", "ללביאה", "בשעה", "שנזקקין", "זה", "עם", "זה"]
def paragraph6 : List String := ["(במדבר", "כד,", "כד)", "וצים", "מיד", "כתים", "אמר", "רב", "ליבון", "אספיר", "(במדבר", "כד,", "כד)", "וענו", "אשור", "וענו", "עבר", "עד", "אשור", "קטלי", "מיקטל", "מכאן", "ואילך", "משעבדי", "שיעבודי"]

def words : List String := paragraph5 ++ paragraph6
abbrev endangered (interposes redemptionTime : Bool) : Bool := interposes && redemptionTime
abbrev killed (beforeAssyria conquered : Bool) : Bool := conquered && beforeAssyria

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["יוחנן", "אוי"]) else
  if p = «rav» then decide ((words.drop 47).take 3 = ["אמר", "רב", "ליבון"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 6 = ["מי", "מטיל", "כסותו", "בין", "לביא", "ללביאה"]) ∧
    (endangered i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 58).take 8 = ["עד", "אשור", "קטלי", "מיקטל", "מכאן", "ואילך", "משעבדי", "שיעבודי"]) ∧
    (killed true true = true ∧ killed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BalaamsWoeAndTheLegionFromKittim
