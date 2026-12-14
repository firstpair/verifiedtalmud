import VerifiedTalmud.Catalog
/-! 2:3:20. The first flag says the ruling follows Rabban Shimon ben Gamliel, the second that the tear at the heart is round. The first tanna forbids every heart-removed skin, whatever the shape of the tear. Practice follows Rabban Shimon ben Gamliel (the Tanna of the Mishnah, catalog entry II), who forbids a skin only when the tear is round and permits it when the tear is straight. -/
namespace Talmud.HeartRemovedSkins
open Catalog

def words : List String := ["וְעוֹרוֹת", "לְבוּבִין.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]

abbrev forbiddenBy (followsRsbg roundTear : Bool) : Bool := if followsRsbg then roundTear else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 3 = ["רִבִּי", "יִרְמְיָה", "בְשֵׁם"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 7).take 4 = ["כְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 2 = ["וְעוֹרוֹת", "לְבוּבִין."]) ∧
    (forbiddenBy false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 6).take 4 = ["הֲלָכָה", "כְּרַבָּן", "שִׁמְעוֹן", "בֶּן"]) ∧
    (forbiddenBy true r = r ∧ forbiddenBy true false ≠ forbiddenBy false false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HeartRemovedSkins
