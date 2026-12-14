import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:13–14. Rabbi Yohanan: Abraham is called only God-fearing, Job perfect, upright, God-fearing and turning from evil. The variable stands for any further count. Rabbi Abba bar Shmuel: Job waived what he was owed, such as the half-peruta the world pays the shopkeeper. The variable counts half-perutot owed. -/
namespace Talmud.JobForgaveTheHalfPeruta
open Catalog

def paragraph13 : List String := ["ויאמר", "ה'", "אל", "השטן", "השמת", "לבך", "אל", "עבדי", "איוב", "כי", "אין", "כמוהו", "בארץ", "וגו'", "א\"ר", "יוחנן", "גדול", "הנאמר", "באיוב", "יותר", "ממה", "שנאמר", "באברהם", "דאילו", "באברהם", "כתיב", "(בראשית", "כב,", "יב)", "כי", "עתה", "ידעתי", "כי", "ירא", "אלהים", "אתה", "ובאיוב", "כתיב", "(איוב", "א,", "ח)", "איש", "תם", "וישר", "ירא", "אלהים", "[וסר", "מרע]"]
def paragraph14 : List String := ["מאי", "וסר", "מרע", "א\"ר", "אבא", "בר", "שמואל", "איוב", "וותרן", "בממונו", "היה", "מנהגו", "של", "עולם", "נותן", "חצי", "פרוטה", "לחנוני", "איוב", "ויתרה", "משלו"]

def words : List String := paragraph13 ++ paragraph14
abbrev praiseCount (fears perfect upright turnsFromEvil : Bool) : Nat := (if fears then 1 else 0) + (if perfect then 1 else 0) + (if upright then 1 else 0) + (if turnsFromEvil then 1 else 0)
abbrev shopkeeperGets (halfPerutot : Nat) (forgiving : Bool) : Nat := if forgiving then 0 else halfPerutot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «abraham» then decide ((words.drop 22).take 1 = ["באברהם"]) else
  if p = «job-of-uz» then decide ((words.drop 18).take 1 = ["באיוב"]) else
  if p = «rabbi-abba-b-shmuel» then decide ((words.drop 52).take 3 = ["אבא", "בר", "שמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abraham» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «rabbi-abba-b-shmuel» = true ∧
     (words.drop 16).take 7 = ["גדול", "הנאמר", "באיוב", "יותר", "ממה", "שנאמר", "באברהם"]) ∧
    (praiseCount true false false false + n < praiseCount true true true true + n) := by
  refine ⟨by decide, ?_⟩
  simp [praiseCount] <;> (try split) <;> omega

theorem consequence (h : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abraham» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «rabbi-abba-b-shmuel» = true ∧
     (words.drop 55).take 4 = ["איוב", "וותרן", "בממונו", "היה"]) ∧
    (shopkeeperGets h true = 0 ∧ shopkeeperGets h false = h) := by
  refine ⟨by decide, ?_⟩
  simp [shopkeeperGets] <;> (try split) <;> omega

end Talmud.JobForgaveTheHalfPeruta
