import VerifiedTalmud.Catalog
/-! 53a:6. Rabbi Yitzḥak reads the name through four couples. Their eight entries are distinct, so no person is being counted in two couples. In the order of the exposition Isaac is paired with Rebecca and Jacob with Leah. Interchanging the partners would introduce a pair missing from the list. -/
namespace Talmud.FourCouplesInHebron
open Catalog

def words : List String := ["שכפולה", "בזוגות", "(בראשית", "לה,", "כז)", "ממרא", "קרית", "ארבע", "א\"ר", "יצחק", "קרית", "הארבע", "זוגות", "אדם", "וחוה", "אברהם", "ושרה", "יצחק", "ורבקה", "יעקב", "ולאה", "(בראשית", "יד,", "א)"]

def couples : List (Person × Person) := [(«adam»,«eve»),(«abraham»,«sarah»),(«isaac»,«rebecca»),(«jacob»,«leah»)]
def people := couples.flatMap fun p => [p.1,p.2]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 9).take 2 = ["יצחק", "קרית"]) else
  if p = «adam» then decide ((words.drop 13).take 1 = ["אדם"]) else
  if p = «eve» then decide ((words.drop 14).take 1 = ["וחוה"]) else
  if p = «abraham» then decide ((words.drop 15).take 1 = ["אברהם"]) else
  if p = «sarah» then decide ((words.drop 16).take 1 = ["ושרה"]) else
  if p = «isaac» then decide ((words.drop 17).take 2 = ["יצחק", "ורבקה"]) else
  if p = «rebecca» then decide ((words.drop 18).take 1 = ["ורבקה"]) else
  if p = «jacob» then decide ((words.drop 19).take 1 = ["יעקב"]) else
  if p = «leah» then decide ((words.drop 20).take 1 = ["ולאה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     inPassage «isaac» = true ∧
     inPassage «rebecca» = true ∧
     inPassage «jacob» = true ∧
     inPassage «leah» = true ∧
     (words.drop 10).take 3 = ["קרית", "הארבע", "זוגות"] ∧
     (words.drop 13).take 8 = ["אדם", "וחוה", "אברהם", "ושרה", "יצחק", "ורבקה", "יעקב", "ולאה"]) ∧
    (couples.length = 4 ∧ people.length = 2 * couples.length ∧ people.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     inPassage «isaac» = true ∧
     inPassage «rebecca» = true ∧
     inPassage «jacob» = true ∧
     inPassage «leah» = true ∧
     (words.drop 17).take 4 = ["יצחק", "ורבקה", "יעקב", "ולאה"]) ∧
    (couples.drop 2 = [(«isaac»,«rebecca»),(«jacob»,«leah»)] ∧ («isaac»,«leah») ∉ couples ∧ («jacob»,«rebecca») ∉ couples) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCouplesInHebron
