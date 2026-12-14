import VerifiedTalmud.Catalog
/-! 1:1:14. View 1 is his, from the day Moses completed the erecting; view 2 is Rebbi Simeon ben Laqish’s, from the command to do as was done that day. Under view 2 the command verse suffices whatever the completion verse. The paragraph notes that the two derivations were already taught, one in Rebbi Joḥanan’s name and one in his. -/
namespace Talmud.DayTheErectionsCeased
open Catalog

def words : List String := ["מְנַיִין", "לַפֵּירוּקִין.", "אָמַר", "רִבִּי", "זְעוּרָה.", "וַיְהִי", "בְּיוֹם", "כַּלּוֹת", "מֹשֶׁה", "לְהָקִים", "אֶת", "הַמִּשְׁכָּן.", "בַּיּוֹם", "שֶׁכָּלוּ", "הֲקָמוֹתָיו.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "כַּאֲשֶׁר", "עָשָׂה", "בַּיּוֹם", "הַזֶּה", "צִוָּה", "יְי", "וגו׳.", "וְלֹא", "כְבָר", "תַּנִּיתָהּ", "חָדָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וְחָדָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]

abbrev derivedFrom (view : Nat) (completionVerse commandVerse : Bool) := if view = 1 then completionVerse else commandVerse

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר."]) else
  if p = «moses» then decide ((words.drop 8).take 1 = ["מֹשֶׁה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 3 = ["בַּיּוֹם", "שֶׁכָּלוּ", "הֲקָמוֹתָיו."]) ∧
    (derivedFrom 1 true false = true ∧ derivedFrom 2 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 5 = ["כַּאֲשֶׁר", "עָשָׂה", "בַּיּוֹם", "הַזֶּה", "צִוָּה"]) ∧
    (derivedFrom 2 c true = true ∧ derivedFrom 1 c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DayTheErectionsCeased
