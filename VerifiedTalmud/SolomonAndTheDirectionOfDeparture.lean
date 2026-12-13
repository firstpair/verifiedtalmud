import VerifiedTalmud.Catalog
/-! 5:2:3–4. Distinguish the direction of travel from the direction one faces. With a straight route, maintaining one’s orientation toward the sanctuary requires walking backward precisely on the outward leg. The return journey keeps the same orientation as the approach exactly when the relation of facing direction to travel reverses too. This models the spatial explanation offered for Solomon’s journey. -/
namespace Talmud.SolomonAndTheDirectionOfDeparture
open Catalog

def paragraph3 : List String := ["יָצָא", "וּבָא", "לֹו", "כְּדֶרֶךְ", "כְּנִיסָתוֹ.", "כְּרִבִּי", "יֹוסֵה.", "בְּרַם", "כְּרִבִּי", "מֵאִיר", "אֲפִילוּ", "בָעֵי", "לָא", "יְכִיל.", "לָמָּה.", "שֶׁלֹּא", "יִתֵּן", "אֲחוֹרָיו", "לַקּוֹדֶשׁ."]
def paragraph4 : List String := ["כְּתִיב", "וַיָּבֹא", "שְׁלֹמֹה", "לַבָּמָה", "אֲשֶׁר", "בְּגִבְעוֹן", "יְרוּשָׁלַ͏ִם.", "מָה", "נָן", "קַיָימִין.", "אִם", "מִירוּשָׁלֵם", "הָיָה", "בָא.", "נֵימַר", "מִירוּשָׁלֵם", "לַבָּמָה.", "אִם", "מִבָּמָה", "הָיָה", "בָא.", "נֵימַר", "מִבָּמָה", "לִירוּשָׁלֵם", "הָיָה", "בָא.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְוּדָמָא.", "לַבָּמָה", "הָיָה", "בָא", "שֶׁלֹּא", "לִיתֵּן", "אֲחוֹרָיו", "לַקּוֹדֶשׁ."]

def words : List String := paragraph3 ++ paragraph4
def facesHoly (approaches backward : Bool) := approaches != backward

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 21).take 1 = ["שְׁלֹמֹה"]) else
  if p = «rabbi-meir» then decide ((words.drop 8).take 2 = ["כְּרִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 4 = ["שֶׁלֹּא", "יִתֵּן", "אֲחוֹרָיו", "לַקּוֹדֶשׁ."] ∧
     (words.drop 20).take 6 = ["וַיָּבֹא", "שְׁלֹמֹה", "לַבָּמָה", "אֲשֶׁר", "בְּגִבְעוֹן", "יְרוּשָׁלַ͏ִם."] ∧
     (words.drop 53).take 4 = ["שֶׁלֹּא", "לִיתֵּן", "אֲחוֹרָיו", "לַקּוֹדֶשׁ."]) ∧
    (facesHoly a b = true ↔ b = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 4 = ["אִם", "מִירוּשָׁלֵם", "הָיָה", "בָא."] ∧
     (words.drop 36).take 4 = ["אִם", "מִבָּמָה", "הָיָה", "בָא."] ∧
     (words.drop 50).take 7 = ["לַבָּמָה", "הָיָה", "בָא", "שֶׁלֹּא", "לִיתֵּן", "אֲחוֹרָיו", "לַקּוֹדֶשׁ."]) ∧
    (facesHoly a b = facesHoly (!a) c ↔ b ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.SolomonAndTheDirectionOfDeparture
