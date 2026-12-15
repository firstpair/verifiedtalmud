import VerifiedTalmud.Catalog
/-! 34a:22. Rav Yehuda raises the question. The edition gives the sum as one hundred dinars. Rav Hamnuna is present, but the paragraph does not resolve his catalog namesakes. The two final placeholders stand for two unnamed people. The fragment reports a claim and contains no verdict about their knowledge. -/
namespace Talmud.YehudaOpensTheQuestionOfCountingMoney
open Catalog

def words : List String := ["יתיב", "רב", "המנונא", "קמיה", "דרב", "יהודה", "ויתיב", "רב", "יהודה", "וקא", "מיבעיא", "ליה", "מנה", "מניתיך", "בפני", "פלוני", "ופלוני"]

abbrev demand : Person × Nat := («rav-yehudah-b-yechezkel»,100)
abbrev placeholders := (words.reverse.take 2).reverse

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 7 = ["רב", "יהודה", "וקא", "מיבעיא", "ליה", "מנה", "מניתיך"]) ∧
    (demand = («rav-yehudah-b-yechezkel»,100)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 14).take 3 = ["בפני", "פלוני", "ופלוני"]) ∧
    (placeholders = ["פלוני","ופלוני"] ∧ placeholders.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaOpensTheQuestionOfCountingMoney
