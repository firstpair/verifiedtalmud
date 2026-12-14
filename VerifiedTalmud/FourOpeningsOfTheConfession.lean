import VerifiedTalmud.Catalog
/-! 87b:5. The first flag marks an individual, the second the prayer leader. The individual says it after his Amida; the leader says it in the middle. Number the openings: 1 “You know the mysteries of the world” (Rav), 2 “From the depths of the heart” (Shmuel), 3 “And in Your Torah it is written” (Levi), 4 “Master of the worlds” (Rabbi Yoḥanan). Each proposes a different one. -/
namespace Talmud.FourOpeningsOfTheConfession
open Catalog

def words : List String := ["והיכן", "אומרו", "יחיד", "אחר", "תפלתו", "ושליח", "צבור", "אומרו", "באמצע", "מאי", "אמר", "אמר", "רב", "אתה", "יודע", "רזי", "עולם", "ושמואל", "אמר", "ממעמקי", "הלב", "ולוי", "אמר", "ובתורתך", "כתוב", "לאמר", "ר'", "יוחנן", "אמר", "רבון", "העולמים"]

abbrev saysAfterAmida (individual leader : Bool) := individual && !leader
abbrev opening (p : Person) : Nat := if p = «rav» then 1 else if p = «shmuel-(amora)» then 2 else if p = «levi-b-sisi» then 3 else if p = «rabbi-yochanan-b-napacha» then 4 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "אתה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 3 = ["ושמואל", "אמר", "ממעמקי"]) else
  if p = «levi-b-sisi» then decide ((words.drop 21).take 3 = ["ולוי", "אמר", "ובתורתך"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 4 = ["ר'", "יוחנן", "אמר", "רבון"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["יחיד", "אחר", "תפלתו", "ושליח", "צבור", "אומרו", "באמצע"]) ∧
    (saysAfterAmida true false = true ∧ saysAfterAmida i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 9 = ["ושמואל", "אמר", "ממעמקי", "הלב", "ולוי", "אמר", "ובתורתך", "כתוב", "לאמר"]) ∧
    (opening «rav» = 1 ∧ opening «shmuel-(amora)» = 2 ∧ opening «levi-b-sisi» = 3 ∧ opening «rabbi-yochanan-b-napacha» = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourOpeningsOfTheConfession
