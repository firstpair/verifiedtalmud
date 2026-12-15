import VerifiedTalmud.Catalog
/-! 2:4:5–6. The four kinds are nice to nice, ugly to ugly, ugly to nice and (“not to mention”) nice to ugly. All four are forbidden between dwellings of others; into one’s own property every move is allowed, since owning brings joy. The same four kinds apply to moving the dead or bones between honored and contemptible graves; into one’s own family plot all are allowed, since a person rests gladly beside his fathers. -/
namespace Talmud.MovingHomesAndBonesOnTheHoliday
open Catalog

def paragraph5 : List String := ["אֵין", "מְפַנִּין", "מִדִּירָה", "נָאָה", "לְדִירָה", "נָאָה", "וְלֹא", "מִדִּירָה", "(נָאָה)", "[כְעוּרָה]", "לְדִירָה", "כְאוּרָה", "וְלֹא", "מִדִּירָה", "כְאוּרָה", "לְדִירָה", "נָאָה.", "אֵין", "צוֹרֶךְ", "לוֹמַר", "מִדִּירָה", "נָאָה", "לְדִירָה", "כְאוּרָה.", "וּבְתוֹךְ", "שֶׁלּוֹ", "אֲפִילוּ", "מִדִּירָה", "נָאָה", "לְדִירָה", "כְאוּרָה.", "שִׂמְחָה", "לָאָדָם", "בְּשָׁעָה", "שֶׁהוּא", "דָר", "בְּתוֹךְ", "שֶׁלּוֹ."]
def paragraph6 : List String := ["אֵין", "מְפַנִּין", "אֶת", "הַמֵּת", "וְאֶת", "הָעֲצָמוֹת", "מִקֶּבֶר", "מְכוּבָּד", "לִמְכוּבָּד", "וְלֹא", "מִבָּזוּי", "לְבָזוּי", "וְלֹא", "מִבָּזוּי", "לִמְכוּבָּד.", "אֵין", "צוֹרֶךְ", "לוֹמַר", "מִן", "הַמְכוּבָּד", "לַבָּזוּי.", "וּבְתוֹךְ", "שֶׁלּוֹ", "אֲפִילוּ", "מִן", "הַמְכוּבָּד", "לַבָּזוּי.", "עָרֵב", "הוּא", "לָאָדָם", "שֶׁהוּא", "נִינּוּחַ", "אֶצֶל", "אֲבוֹתָיו."]

def words : List String := paragraph5 ++ paragraph6
abbrev forbiddenMoves (own : Bool) : Nat := if own then 0 else 4

theorem textualCase  :
    ((words.drop 24).take 6 = ["וּבְתוֹךְ", "שֶׁלּוֹ", "אֲפִילוּ", "מִדִּירָה", "נָאָה", "לְדִירָה"]) ∧
    (forbiddenMoves false = 4 ∧ forbiddenMoves true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 59).take 5 = ["וּבְתוֹךְ", "שֶׁלּוֹ", "אֲפִילוּ", "מִן", "הַמְכוּבָּד"]) ∧
    (forbiddenMoves true + 4 = forbiddenMoves false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MovingHomesAndBonesOnTheHoliday
