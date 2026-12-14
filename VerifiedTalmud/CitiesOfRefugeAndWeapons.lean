import VerifiedTalmud.Catalog
/-! 10a:7–8. The first flag says the place is an intermediate-sized town, the second that it has water, brought by canal if necessary. Both are required; small settlements and large cities are excluded. The first flag selects Rabbi Neḥemya’s view, the second says the goods are weapons or hunting tools. Rabbi Neḥemya forbids their sale; the Rabbis permit it. Both forbid spreading nets there. -/
namespace Talmud.CitiesOfRefugeAndWeapons
open Catalog

def paragraph7 : List String := ["גופא", "ערים", "הללו", "אין", "עושין", "אותן", "לא", "טירין", "קטנים", "ולא", "כרכין", "גדולים", "אלא", "עיירות", "בינוניות", "ואין", "מושיבין", "אותן", "אלא", "במקום", "מים", "ואם", "אין", "שם", "מים", "מביאין", "להם", "מים", "ואין", "מושיבין", "אותן", "אלא", "במקום", "שווקים", "ואין", "מושיבין", "אותן", "אלא", "במקום", "אוכלוסין", "נתמעטו", "אוכלוסיהן", "מוסיפין", "עליהן", "נתמעטו", "דיוריהן", "מביאין", "להם", "כהנים", "לוים", "וישראלים"]
def paragraph8 : List String := ["ואין", "מוכרין", "בהן", "לא", "כלי", "זיין", "ולא", "כלי", "מצודה", "דברי", "רבי", "נחמיה", "וחכמים", "מתירין", "ושוין", "שאין", "פורסין", "בתוכן", "מצודות", "ואין", "מפשילין", "לתוכן", "חבלים", "כדי", "שלא", "תהא", "רגל", "גואל", "הדם", "מצויה", "שם"]

def words : List String := paragraph7 ++ paragraph8
abbrev refugeSite (intermediateTown hasWater : Bool) := intermediateTown && hasWater
abbrev weaponsSaleAllowed (nehemiahView weapons : Bool) := !(nehemiahView && weapons)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 60).take 5 = ["דברי", "רבי", "נחמיה", "וחכמים", "מתירין"]) else
  false

theorem textualCase (t w : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 12).take 9 = ["אלא", "עיירות", "בינוניות", "ואין", "מושיבין", "אותן", "אלא", "במקום", "מים"]) ∧
    (refugeSite t w = true ↔ t = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

theorem consequence (n w : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 51).take 9 = ["ואין", "מוכרין", "בהן", "לא", "כלי", "זיין", "ולא", "כלי", "מצודה"]) ∧
    (weaponsSaleAllowed n w = false ↔ n = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

end Talmud.CitiesOfRefugeAndWeapons
