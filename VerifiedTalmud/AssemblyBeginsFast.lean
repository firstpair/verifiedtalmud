import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 1:6:2. Rabbi Zeira reports a reading keyed to the assembly. During the day the model switches when the people gather. In the day-and-assembly reading the point of gathering affects daytime alone, preserving the stated permission at night. -/
namespace Talmud.AssemblyBeginsFast
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "זְעוּרָה", "בְשֵׁם", "רַב", "יִרְמְיָה.", "הָעוֹשֶׂה", "מְלָאכָה", "בְתַעֲנִית", "צִיבּוּר", "כְּעוֹשֶׂה", "מְלָאכָה", "בְיוֹם", "הַכִּיפּוּרִים.", "מַה", "טַעַם.", "קַדְּשׁוּ", "צוֹם", "קִרְאוּ", "עֲצָרָה.", "וְהָא", "תַנֵּי.", "הַלַּיְלָה", "מוּתָּר", "וְהַיּוֹם", "אָסוּר.", "אָמַר", "רִבִּי", "זְעוּרָה.", "קִיְימָהּ", "אַבָּא", "בַּר", "יִרְמְיָה.", "אִסְפוּ", "עָם.", "מִשְּׁעַת", "אֲסִיפַת", "עַם."]

def restricted (day assembled : Bool) := day && assembled

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 3 = ["בְשֵׁם", "רַב", "יִרְמְיָה."]) else
  if p = «rebbi-abba-b-jeremiah» then decide ((words.drop 30).take 3 = ["אַבָּא", "בַּר", "יִרְמְיָה."]) else
  if p = «yoel» then decide ((words.drop 16).take 4 = ["קַדְּשׁוּ", "צוֹם", "קִרְאוּ", "עֲצָרָה."]) else
  false

theorem textualCase (a : Bool) :
    (participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-abba-b-jeremiah» = true ∧
     participant «yoel» = true) ∧
    ((inPassage «rav-zera» = true ∧
     (words.drop 22).take 4 = ["הַלַּיְלָה", "מוּתָּר", "וְהַיּוֹם", "אָסוּר."] ∧
     (words.drop 35).take 3 = ["מִשְּׁעַת", "אֲסִיפַת", "עַם."]) ∧
    (restricted true a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-abba-b-jeremiah» = true ∧
     participant «yoel» = true) ∧
    ((inPassage «rav-zera» = true ∧
     (words.drop 16).take 4 = ["קַדְּשׁוּ", "צוֹם", "קִרְאוּ", "עֲצָרָה."] ∧
     (words.drop 33).take 2 = ["אִסְפוּ", "עָם."]) ∧
    (restricted d true ≠ restricted d false ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AssemblyBeginsFast
