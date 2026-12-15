import VerifiedTalmud.Catalog
/-! 11b:11. The first flag says he used the Temple vessels, the second that he exalted himself against the Lord of heaven, as Daniel told him. That night Belshazzar was slain. Darius was sixty-two years old. -/
namespace Talmud.BelshazzarSlainDariusAtSixtyTwo
open Catalog

def words : List String := ["היינו", "דקאמר", "ליה", "דניאל", "(דניאל", "ה,", "כג)", "ועל", "מרי", "שמיא", "התרוממת", "ולמאניא", "די", "בייתיה", "היתיו", "קדמך", "וכתיב", "(דניאל", "ה,", "ל)", "ביה", "בליליא", "קטיל", "בלשאצר", "מלכא", "[כשדאי]", "וכתיב", "(דניאל", "ו,", "א)", "ודריוש", "מדאה", "קבל", "מלכותא", "כבר", "שנין", "שתין", "ותרתין"]

abbrev dariusAge : Nat := 60 + 2
abbrev punished (usedTempleVessels exaltedHimself : Bool) : Bool := usedTempleVessels && exaltedHimself

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 3).take 1 = ["דניאל"]) else
  if p = «belshatzar» then decide ((words.drop 23).take 1 = ["בלשאצר"]) else
  if p = «darius» then decide ((words.drop 30).take 1 = ["ודריוש"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «daniel» = true ∧
     inPassage «belshatzar» = true ∧
     inPassage «darius» = true ∧
     (words.drop 20).take 4 = ["ביה", "בליליא", "קטיל", "בלשאצר"]) ∧
    (punished true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «daniel» = true ∧
     inPassage «belshatzar» = true ∧
     inPassage «darius» = true ∧
     (words.drop 34).take 4 = ["כבר", "שנין", "שתין", "ותרתין"]) ∧
    (dariusAge = 62) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BelshazzarSlainDariusAtSixtyTwo
