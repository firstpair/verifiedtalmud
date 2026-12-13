import VerifiedTalmud.Catalog
/-! 7:2:4. Rabbi Yose recalls a distinction between a vineyard and a single vine. Extending the rule to a single vine changes the earlier classification exactly for a point inside the relevant space of a lone vine. Illustrate the ten-unit space by the integral heights zero through nine. For each starting height inside this range, there is a unique first integral rise that leaves it. The rise equals the difference between ten and the starting height. This convention is explicit to avoid deciding the boundary from the numeral alone. -/
namespace Talmud.YoseAndTheAirspaceOfASingleVine
open Catalog

def words : List String := ["רִבִּי", "שְׁמוּאֵל", "בְשֵׁם", "רִבִּי", "זְעִירָא", "עַל", "גַּבֵּי", "זְמוֹרָה", "הִיא", "מַתְנִיתָא.", "רִבִּי", "בּוּן", "בַּר", "חִיָיא", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "לַאֲוֵיר", "עֲשָׂרָה", "הִיא", "מַתְנִיתָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "הֲוֵינָן", "סָבְרִין", "כֶּרֶם", "יֵשׁ", "לוֹ", "אֲוֵיר", "גֶּפֶן", "יְחִידִית", "אֵין", "לָהּ", "אֲוֵיר.", "מִן", "מַה", "דְּאָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיא", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "לַאֲוֵיר", "עֲשָׂרָה", "הִיא", "מַתְנִיתָא.", "הָדָא", "אָמְרָה", "אֲפִילוּ", "גֶּפֶן", "יְחִידִית", "יֵשׁ", "לָהּ", "אֲוֵיר."]

def oldRule (vineyard inside : Bool) := vineyard && inside
def revised (inside : Bool) := inside

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 15).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 25).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (v i : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 29).take 9 = ["כֶּרֶם", "יֵשׁ", "לוֹ", "אֲוֵיר", "גֶּפֶן", "יְחִידִית", "אֵין", "לָהּ", "אֲוֵיר."] ∧
     (words.drop 57).take 6 = ["אֲפִילוּ", "גֶּפֶן", "יְחִידִית", "יֵשׁ", "לָהּ", "אֲוֵיר."]) ∧
    (oldRule v i ≠ revised i ↔ v = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases i <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 20).take 4 = ["לַאֲוֵיר", "עֲשָׂרָה", "הִיא", "מַתְנִיתָה."] ∧
     (words.drop 51).take 4 = ["לַאֲוֵיר", "עֲשָׂרָה", "הִיא", "מַתְנִיתָא."]) ∧
    (a < 10 → ((10 ≤ a+b ∧ a+(b-1) < 10) ↔ b = 10-a)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YoseAndTheAirspaceOfASingleVine
