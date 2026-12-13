import VerifiedTalmud.Catalog
/-! 44a:22. A whole-word count isolates the noun in the quotation. The final form adds a suffix. The transmission through Rabbi Ḥiyya bar Abba precedes the explanation of Rabbi Akiva. The three-word citation ends where the gloss begins. -/
namespace Talmud.AkivaHouseDerivation
open Catalog

def words : List String := ["אלא", "קרובת", "חלוצתו", "לרבי", "עקיבא", "הוי", "ממזר", "אמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "היינו", "טעמא", "דר\"ע", "דאמר", "קרא", "בית", "חלוץ", "הנעל", "הכתוב", "קראו", "ביתו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 19).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["עקיבא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 9).take 1 = ["חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 5 = ["דאמר", "קרא", "בית", "חלוץ", "הנעל"] ∧
     (words.drop 22).take 3 = ["הכתוב", "קראו", "ביתו"]) ∧
    (hits = [19] ∧ 24 + 1 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 3 = ["חייא", "בר", "אבא"] ∧
     (words.drop 13).take 4 = ["יוחנן", "היינו", "טעמא", "דר\"ע"] ∧
     (words.drop 22).take 3 = ["הכתוב", "קראו", "ביתו"]) ∧
    (9 < 13 ∧ 13 < hits.headD 0 ∧ hits.headD 0 + 3 = 22) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaHouseDerivation
