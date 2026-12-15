import VerifiedTalmud.Catalog
/-! 60a:13. The three entrants in the proof text are Eliakim, Shebna and Joah. Their torn garments supply the precedent. The reported words belong to Rabshakeh and reach Hezekiah. Neither occupies a place in the messenger list. -/
namespace Talmud.TheThreeMessengersWithTornClothes
open Catalog

def words : List String := ["קורעין", "מנלן", "דכתיב", "(מלכים", "ב", "יח,", "לז)", "ויבא", "אליקים", "בן", "חלקיהו", "[וגו']", "ושבנא", "הסופר", "ויואח", "בן", "אסף", "המזכיר", "אל", "חזקיהו", "קרועי", "בגדים", "ויגידו", "לו", "את", "דברי", "רבשקה:"]

abbrev bearers : List Person := [«eliakim»,«shevna»,«joahe-son-of-asaph»]
abbrev report := («rabshakeh»,«hezekiah»)

def inPassage (p : Person) : Bool :=
  if p = «eliakim» then decide ((words.drop 8).take 3 = ["אליקים", "בן", "חלקיהו"]) else
  if p = «shevna» then decide ((words.drop 12).take 2 = ["ושבנא", "הסופר"]) else
  if p = «joahe-son-of-asaph» then decide ((words.drop 14).take 3 = ["ויואח", "בן", "אסף"]) else
  if p = «hezekiah» then decide ((words.drop 19).take 1 = ["חזקיהו"]) else
  if p = «rabshakeh» then decide ((words.drop 26).take 1 = ["רבשקה:"]) else
  false

theorem textualCase  :
    (inPassage «eliakim» = true ∧
     inPassage «shevna» = true ∧
     inPassage «joahe-son-of-asaph» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «rabshakeh» = true ∧
     (words.drop 7).take 4 = ["ויבא", "אליקים", "בן", "חלקיהו"] ∧
     (words.drop 12).take 6 = ["ושבנא", "הסופר", "ויואח", "בן", "אסף", "המזכיר"] ∧
     (words.drop 20).take 2 = ["קרועי", "בגדים"]) ∧
    (bearers.length = 3 ∧ bearers.Nodup ∧ bearers.getLast? = some «joahe-son-of-asaph») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «eliakim» = true ∧
     inPassage «shevna» = true ∧
     inPassage «joahe-son-of-asaph» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «rabshakeh» = true ∧
     (words.drop 18).take 9 = ["אל", "חזקיהו", "קרועי", "בגדים", "ויגידו", "לו", "את", "דברי", "רבשקה:"]) ∧
    (report.1 ∉ bearers ∧ report.2 ∉ bearers ∧ report.1 ≠ report.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeMessengersWithTornClothes
