import VerifiedTalmud.Catalog
/-! 20b:3. Rabbi Yehoshua ben Levi rules as Rabban Shimon ben Gamliel: a dargash is not overturned. The first flag marks a dargash, the second a bed whose posts protrude. Plain Rabbi Ya’akov is left unnamed; Rabban Shimon ben Gamliel is taken to be the second of that name, the Tanna of the Usha generation. A bed whose posts protrude is stood on its side, not overturned; an ordinary bed is overturned. -/
namespace Talmud.DargashIsNotOverturned
open Catalog

def words : List String := ["אמר", "ר'", "יעקב", "אמר", "ר'", "יהושע", "בן", "לוי", "הלכה", "כרשב\"ג", "אמר", "רבי", "יעקב", "בר", "אמי", "מטה", "שנקליטיה", "יוצאין", "זוקפה", "ודיו:"]

abbrev overturn (dargash postsProtrude : Bool) : Bool := !dargash && !postsProtrude

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 9).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 4 = ["יהושע", "בן", "לוי", "הלכה"]) ∧
    (overturn true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (q : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 15).take 4 = ["מטה", "שנקליטיה", "יוצאין", "זוקפה"]) ∧
    (overturn false true = false ∧ overturn false false = true ∧ overturn true q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.DargashIsNotOverturned
