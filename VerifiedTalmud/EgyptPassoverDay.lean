import VerifiedTalmud.Catalog
/-! 9:5:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.EgyptPassoverDay
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵה.", "אַף", "רִבִּי", "יוֹסֵה", "הַגָּלִילִי", "דִּכְוָותְהוֹן.", "דָּתַנֵּי.", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "אוֹמֵר.", "אוֹמֵר", "אֲנִי", "שֶׁלֹּא", "הָיָה", "פֶסַח", "מִצְרַיִם", "אֶלָּא", "יוֹם", "אֶחַד", "בִּלָבַד.", "שֶׁנֶּאֱמַר", "וְלֹא", "יֵאָכֵל", "חָמֵץ.", "הַיּוֹם."]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yose-hagelili» then atWords ["רִבִּי", "יוֹסֵי", "הַגָּלִילִי"] else
  []

theorem premise :
    witness «rabbi-yose-hagelili» = [9] ∧
    atWords ["רִבִּי", "יוֹסֵה", "הַגָּלִילִי"] = [4] ∧
    atWords ["רִבִּי", "יוֹסֵי", "הַגָּלִילִי"] = [9] := by decide

theorem analysis :
    witness «rabbi-yose-hagelili» = [9] ∧
    atWords ["פֶסַח", "מִצְרַיִם", "אֶלָּא", "יוֹם", "אֶחַד", "בִּלָבַד."] = [17] ∧
    atWords ["וְלֹא", "יֵאָכֵל", "חָמֵץ.", "הַיּוֹם."] = [24] := by decide

end Talmud.EgyptPassoverDay
