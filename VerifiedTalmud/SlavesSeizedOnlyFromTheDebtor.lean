import VerifiedTalmud.Catalog
/-! 11b:11–12. Ulla citing Rabbi Elazar: slaves are collectible like land. The flags mark a slave and land; other movables are not covered by this ruling. Rav Naḥman asks whether this holds even from orphans; Ulla answers only from the debtor himself, and Rav Naḥman objects that from the debtor one collects even the cloak on his shoulders. The flags mark collection from orphans and from the living debtor. -/
namespace Talmud.SlavesSeizedOnlyFromTheDebtor
open Catalog

def paragraph11 : List String := ["ואמר", "עולא", "א\"ר", "אלעזר", "הלכתא", "גובין", "מן", "העבדים"]
def paragraph12 : List String := ["אמר", "ליה", "ר\"נ", "לעולא", "אמר", "רבי", "אלעזר", "אפי'", "מיתמי", "לא", "מיניה", "מיניה", "אפי'", "מגלימא", "דעל", "כתפיה"]

def words : List String := paragraph11 ++ paragraph12
abbrev collectible (slave land : Bool) := slave || land
abbrev collectSlaves (orphans debtorAlive : Bool) := debtorAlive && !orphans

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["ואמר", "עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 3 = ["א\"ר", "אלעזר", "הלכתא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 4 = ["אמר", "ליה", "ר\"נ", "לעולא"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 4 = ["הלכתא", "גובין", "מן", "העבדים"]) ∧
    (collectible s l = false ↔ s = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (o d : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 2 = ["מיניה", "מיניה"]) ∧
    (collectSlaves o d = true ↔ d = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.SlavesSeizedOnlyFromTheDebtor
