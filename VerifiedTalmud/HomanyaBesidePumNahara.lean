import VerifiedTalmud.Catalog
/-! 72b:3. The verse names Jacob. The edition reads this as referring to the people even in exile. The last words of the citation precede Rav Yehuda’s example. The example relates Homanya to Pum Nahara. The ordered pair preserves the direction of the illustration in the verse’s application. -/
namespace Talmud.HomanyaBesidePumNahara
open Catalog

def words : List String := ["(איכה", "א,", "יז)", "צוה", "ה'", "ליעקב", "סביביו", "צריו", "רב", "יהודה", "אמר", "כגון", "הומניא", "לפום", "נהרא"]

abbrev cityPair : Person × (String × String) := («rav-yehudah-b-yechezkel»,("Homanya","Pum Nahara"))

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 5).take 1 = ["ליעקב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «jacob» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 5 = ["צוה", "ה'", "ליעקב", "סביביו", "צריו"]) ∧
    (words[5]? = some "ליעקב" ∧ (words.drop 6).take 2 = ["סביביו","צריו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jacob» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 7 = ["רב", "יהודה", "אמר", "כגון", "הומניא", "לפום", "נהרא"]) ∧
    (cityPair.1 = «rav-yehudah-b-yechezkel» ∧ cityPair.2 = ("Homanya","Pum Nahara") ∧ (words.reverse.take 3).reverse = ["הומניא","לפום","נהרא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HomanyaBesidePumNahara
