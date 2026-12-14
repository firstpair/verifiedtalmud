import VerifiedTalmud.Catalog
/-! 28a:8–9. The flags mark a traveller carrying an offering and one who disguises it. The guards stop whoever openly brings wood or first fruits. They covered the baskets of first fruits with dried figs, so the offering was disguised and they were not stopped. -/
namespace Talmud.FirstFruitsHiddenUnderFigs
open Catalog

def paragraph8 : List String := ["אמרו", "פעם", "אחת", "גזרה", "המלכות", "גזירה", "על", "ישראל", "שלא", "יביאו", "עצים", "למערכה", "ושלא", "יביאו", "בכורים", "לירושלים", "והושיבו", "פרוזדאות", "על", "הדרכים", "כדרך", "שהושיב", "ירבעם", "בן", "נבט", "שלא", "יעלו", "ישראל", "לרגל"]
def paragraph9 : List String := ["מה", "עשו", "כשרין", "(שבאותו", "הדור", "ויראי", "חטא)", "הביאו", "סלי", "בכורים", "וחיפום", "בקציעות", "ונטלום", "ועלי", "על", "כתפיהן", "וכיון", "שהגיעו", "אצל", "פרוזדאות", "אמרו", "להם", "להיכן", "אתם", "הולכין", "אומרין", "להם", "לעשות", "שני", "עיגולי", "דבילה", "במכתשת", "שלפנינו", "ובעלי", "שעל", "כתפינו", "כיון", "שעברו", "מהן", "עיטרום", "בסלים", "והביאום", "לירושלים"]

def words : List String := paragraph8 ++ paragraph9
abbrev stopped (carriesOffering disguised : Bool) := carriesOffering && !disguised

def inPassage (p : Person) : Bool :=
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 22).take 3 = ["ירבעם", "בן", "נבט"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 8).take 8 = ["שלא", "יביאו", "עצים", "למערכה", "ושלא", "יביאו", "בכורים", "לירושלים"]) ∧
    (stopped true false = true ∧ stopped false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 39).take 2 = ["וחיפום", "בקציעות"]) ∧
    (stopped true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstFruitsHiddenUnderFigs
