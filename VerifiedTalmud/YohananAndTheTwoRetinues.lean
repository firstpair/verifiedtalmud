import VerifiedTalmud.Catalog
/-! 94b:12. Use the two leaders as representatives of the companies in Rabbi Yoḥanan’s reading. The company made into a feeding trough cannot also be the beneficiary. The two named leaders occupy fixed roles. Reversing them cannot satisfy the same reading of the prophecy about Assyria. -/
namespace Talmud.YohananAndTheTwoRetinues
open Catalog

def words : List String := ["מיד", "קפץ", "הקב\"ה", "ונשבע", "דמייתינא", "ליה", "שנאמר", "(ישעיהו", "יד,", "כד)", "נשבע", "ה'", "צבאות", "לאמר", "אם", "לא", "כאשר", "דמיתי", "כן", "היתה", "וכאשר", "יעצתי", "היא", "תקום", "לשבור", "אשור", "בארצי", "ועל", "הרי", "אבוסנו", "וסר", "מעליהם", "עולו", "וסבלו", "מעל", "שכמו", "יסור", "א\"ר", "יוחנן", "אמר", "הקב\"ה", "יבא", "סנחריב", "וסיעתו", "ויעשה", "אבוס", "לחזקיהו", "ולסיעתו"]

def serves (a b : Person) := a = «sennacherib» ∧ b = «hezekiah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 1 = ["יוחנן"]) else
  if p = «sennacherib» then decide ((words.drop 42).take 1 = ["סנחריב"]) else
  if p = «hezekiah» then decide ((words.drop 46).take 1 = ["לחזקיהו"]) else
  false

theorem textualCase (a b : Person) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «sennacherib» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 41).take 7 = ["יבא", "סנחריב", "וסיעתו", "ויעשה", "אבוס", "לחזקיהו", "ולסיעתו"]) ∧
    (serves a b → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,rfl⟩; decide

theorem consequence (a b : Person) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «sennacherib» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 24).take 3 = ["לשבור", "אשור", "בארצי"] ∧
     (words.drop 44).take 4 = ["ויעשה", "אבוס", "לחזקיהו", "ולסיעתו"]) ∧
    (serves a b → ¬ serves b a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,rfl⟩; unfold serves; decide

end Talmud.YohananAndTheTwoRetinues
