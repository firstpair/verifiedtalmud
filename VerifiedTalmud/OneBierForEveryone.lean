import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:25. Use dargash only as a label. The contrast works without settling the descriptions offered by Ulla and by Rav Taḥlifa bar Ma’arava in the account involving Ravin. Assume the two groups follow the stated custom. Read the sentence through 27b, alongside the earlier rule on covering faces. In this model the new custom erases the visible difference in biers while leaving the earlier practice of the poor unchanged. -/
namespace Talmud.OneBierForEveryone
open Catalog

def words : List String := ["בראשונה", "היו", "מוציאין", "עשירים", "בדרגש", "ועניים"]
def context27ap13 : List String := ["כי", "אתא", "רבין", "אמר", "ליה", "ההוא", "מרבנן", "ורב", "תחליפא", "בר", "מערבא", "שמיה", "דהוה", "שכיח", "בשוקא", "דגילדאי", "מאי", "דרגש", "ערסא", "דצלא"]
def context27ap7 : List String := ["מאי", "דרגש", "אמר", "עולא", "ערסא", "דגדא"]
def context27ap24 : List String := ["בראשונה", "היו", "מגלין", "פני", "עשירים", "ומכסין", "פני", "עניים", "מפני", "שהיו", "מושחרין", "פניהן", "מפני", "בצורת", "והיו", "עניים", "מתביישין", "התקינו", "שיהו", "מכסין", "פני", "הכל", "מפני", "כבודן", "של", "עניים"]
def context27bp1 : List String := ["בכליכה", "והיו", "עניים", "מתביישין", "התקינו", "שיהו", "הכל", "מוציאין", "בכליכה", "מפני", "כבודן", "של", "עניים"]


inductive Bier where
  | dargash | plain
  deriving DecidableEq
def observed (newCustom wealthy : Bool) : Bier :=
  if newCustom || !wealthy then .plain else .dargash

def inPassage (p : Person) : Bool :=
  if p = «rav-tahlifa-b-maarava» then decide ((context27ap13.drop 7).take 4 = ["ורב", "תחליפא", "בר", "מערבא"]) else
  if p = «ravin» then decide ((context27ap13.drop 0).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «ulla» then decide ((context27ap7.drop 2).take 4 = ["אמר", "עולא", "ערסא", "דגדא"]) else
  false

theorem earlier (w v : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 0).take 5 = ["בראשונה", "היו", "מוציאין", "עשירים", "בדרגש"]) ∧
    (observed false w = observed false v ↔ w = v) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases v <;> decide

theorem equalTreatment (w v : Bool) :
    ((context27ap24.drop 17).take 5 = ["התקינו", "שיהו", "מכסין", "פני", "הכל"] ∧
     (context27bp1.drop 4).take 9 = ["התקינו", "שיהו", "הכל", "מוציאין", "בכליכה", "מפני", "כבודן", "של", "עניים"] ∧
     (words.drop 0).take 6 = ["בראשונה", "היו", "מוציאין", "עשירים", "בדרגש", "ועניים"]) ∧
    (observed true w = observed true v ∧ observed true w = observed false false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases v <;> decide

end Talmud.OneBierForEveryone
