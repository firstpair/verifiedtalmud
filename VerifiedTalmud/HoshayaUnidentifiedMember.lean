import VerifiedTalmud.Catalog
/-! 7:6:6. Assume all members remain possible and use zero-based indices. For every proposed identification in a group of at least two there is a different possible member. Under the same symmetric model, knowing the affected member is unique as a candidate is possible only in a group of size one. -/
namespace Talmud.HoshayaUnidentifiedMember
open Catalog

def words : List String := ["בְּנֵי", "חֲבוּרָה", "שֶׁנִּיטְמָא", "אֶחָד", "מֵהֶן.", "וְאֵין", "יָדוּעַ", "אֵי", "זֶהוּ.", "[צְרִיכִין", "לַעֲשׂוֹת", "פֶּסַח", "שֵׁנִי.", "צִבּוּר", "שֶׁנִּטְמָא", "אֶחָד", "מֵהֶן.", "וְאֵין", "יָדוּעַ", "אֵיזֶהוּ.]", "רִבִּי", "זְעוּרָא", "אָמַר.", "יַעֲשׂוּ", "בְטוּמְאָה.", "תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "יַעֲשׂוּ", "כִסְפֵיקָן.", "לֹא", "מִסְתַּבְּרָא", "דְלֹא", "כְהָדָא", "דְתַנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "שֶׁלֹּא", "לַעֲנוֹשׁ", "לְיָחִיד", "כָּרֵת."]

def possibleMember (size index : Nat) := index < size

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 21).take 1 = ["זְעוּרָא"]) else
  if p = «rav-hoshaya» then decide ((words.drop 27).take 1 = ["הוֹשַׁעְיָה."]) else
  false

theorem textualCase (n i : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 2).take 3 = ["שֶׁנִּיטְמָא", "אֶחָד", "מֵהֶן."] ∧
     (words.drop 5).take 4 = ["וְאֵין", "יָדוּעַ", "אֵי", "זֶהוּ."] ∧
     (words.drop 25).take 5 = ["תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "יַעֲשׂוּ", "כִסְפֵיקָן."]) ∧
    (2 ≤ n → ∃ j, possibleMember n j ∧ j ≠ i) := by
  refine ⟨by decide, ?_⟩
  intro h
  by_cases e : i = 0
  · exact ⟨1, h, by omega⟩
  · exact ⟨0, by unfold possibleMember; omega, by omega⟩

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 37).take 4 = ["שֶׁלֹּא", "לַעֲנוֹשׁ", "לְיָחִיד", "כָּרֵת."]) ∧
    ((∃ i, possibleMember n i ∧ ∀ j, possibleMember n j → j = i) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold possibleMember
  constructor
  · rintro ⟨i,h,u⟩
    have z := u 0 (by omega)
    by_cases hn : n = 1
    · exact hn
    have o := u 1 (by omega)
    omega
  · intro h
    exact ⟨0, by omega, by intro y hy; omega⟩

end Talmud.HoshayaUnidentifiedMember
