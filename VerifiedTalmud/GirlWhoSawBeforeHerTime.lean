import VerifiedTalmud.Catalog
/-! 10b:2–3. The flag marks that her time has come and the number counts sightings. Before her time, after a first and second sighting her spittle and treading are pure. If the ruling belongs to Rabbi Shimon ben Yehotzadak alone it is one opinion against two; numbers count the holders of each view. -/
namespace Talmud.GirlWhoSawBeforeHerTime
open Catalog

def paragraph2 : List String := ["אמר", "עולא", "א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק", "תינוקת", "שלא", "הגיע", "זמנה", "לראות", "וראתה", "פעם", "ראשונה", "ושניה", "רוקה", "ומדרסה", "בשוק", "טהור", "כתמה", "נמי", "טהור", "ולא", "ידענא", "אם", "דידיה", "אם", "דרביה"]
def paragraph3 : List String := ["למאי", "נפקא", "מינה", "למיהוי", "דבריו", "של", "אחד", "במקום", "שנים"]

def words : List String := paragraph2 ++ paragraph3
abbrev pureSpittle (timeReached : Bool) (sightings : Nat) : Bool := !timeReached && sightings ≤ 2
abbrev outweighed (holders opponents : Nat) : Bool := holders < opponents

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["יוחנן", "משום"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 5).take 3 = ["ר\"ש", "בן", "יהוצדק"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 13).take 4 = ["וראתה", "פעם", "ראשונה", "ושניה"]) ∧
    (pureSpittle false 2 = true ∧ pureSpittle false 3 = false ∧ pureSpittle true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 34).take 5 = ["דבריו", "של", "אחד", "במקום", "שנים"]) ∧
    (outweighed 1 2 = true ∧ outweighed 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GirlWhoSawBeforeHerTime
