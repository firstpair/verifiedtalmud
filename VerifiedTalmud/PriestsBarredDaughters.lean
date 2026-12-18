import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 74b:5–6. The first flag marks a ḥalal father, the second two converts as parents, following Rabbi Eliezer ben Ya’akov (not linked: the catalog has two indistinguishable entries for him). According to Rabbi Dostai ben Yehuda the daughter follows her Israelite mother, so a priest may marry her and the rule stands. -/
namespace Talmud.PriestsBarredDaughters
open Catalog

def paragraph5 : List String := ["אלא", "אמר", "רב", "נתן", "בר", "הושעיא", "ה\"ק", "כל", "שכהן", "אסור", "לישא", "את", "בתו", "ומאי", "ניהו", "גר", "שנשא", "גיורת", "וכר'", "אליעזר", "בן", "יעקב", "מותרין", "לבא", "זה", "בזה"]
def paragraph6 : List String := ["וכללא", "הוא", "דכל", "שכהן", "אסור", "לישא", "את", "בתו", "מותרים", "לבא", "זה", "בזה", "הרי", "חלל", "שנשא", "בת", "ישראל", "דכהן", "אסור", "לישא", "בתו", "ואסורין", "נמי", "לבא", "זה", "בזה", "לא", "קשיא", "כר'", "דוסתאי", "בן", "יהודה"]

def words : List String := paragraph5 ++ paragraph6
abbrev priestBars (fatherHalal bothConverts : Bool) := fatherHalal || bothConverts
abbrev dostaiBars (fatherHalal motherIsraelite : Bool) := fatherHalal && !motherIsraelite

def inPassage (p : Person) : Bool :=
  if p = «rebbi-nathan-b-hoshaiah» then decide ((words.drop 2).take 4 = ["רב", "נתן", "בר", "הושעיא"]) else
  if p = «rabbi-dostai-b-yehuda» then decide ((words.drop 55).take 3 = ["דוסתאי", "בן", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-yevamot-60a» then decide ((paragraph5.drop 18).take 4 = ["וכר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase (h : Bool) :
    (participant «eliezer-ben-yaakov-yevamot-60a» = true) ∧
    ((inPassage «rebbi-nathan-b-hoshaiah» = true ∧
     inPassage «rabbi-dostai-b-yehuda» = true ∧
     (words.drop 15).take 3 = ["גר", "שנשא", "גיורת"]) ∧
    (priestBars h true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    (participant «eliezer-ben-yaakov-yevamot-60a» = true) ∧
    ((inPassage «rebbi-nathan-b-hoshaiah» = true ∧
     inPassage «rabbi-dostai-b-yehuda» = true ∧
     (words.drop 38).take 5 = ["הרי", "חלל", "שנשא", "בת", "ישראל"]) ∧
    (dostaiBars true m = !m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PriestsBarredDaughters
