import VerifiedTalmud.Catalog
/-! 11:1:3. Rabbi Immi’s report from Rabbi Yose ben Ḥanina lists anointing, washing the face and pouring a cup as distinct exclusions. The three examples exhaust the explicit list, leaving the status of other work to independent evidence. -/
namespace Talmud.AmmiWidowPrivateServices
open Catalog

def words : List String := ["רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "אַף", "הִיא", "אֵינָהּ", "עוֹשָׂה", "אוֹתָן", "דְּבָרִים", "שֶׁלְּיִיחוּד.", "מָה", "הֶן", "דְּבָרִים", "שֶׁלְּיִיחוּד.", "סָכָה", "לְהוֹן", "אֶת", "גּוּפָן", "וּמְרַחֶצֶת", "לְהוֹן", "אֶת", "פְּנֵיהֶן", "וּמוֹזֶגֶת", "לְהוֹן", "אֶת", "הַכּוֹס."]

inductive Task where | anoint | wash | pour | other deriving DecidableEq
def namedTasks := [Task.anoint, Task.wash, Task.pour]
def privateTask (x : Task) := x ∈ namedTasks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 3).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 7 = ["אַף", "הִיא", "אֵינָהּ", "עוֹשָׂה", "אוֹתָן", "דְּבָרִים", "שֶׁלְּיִיחוּד."] ∧
     (words.drop 18).take 12 = ["סָכָה", "לְהוֹן", "אֶת", "גּוּפָן", "וּמְרַחֶצֶת", "לְהוֹן", "אֶת", "פְּנֵיהֶן", "וּמוֹזֶגֶת", "לְהוֹן", "אֶת", "הַכּוֹס."]) ∧
    (namedTasks.Nodup ∧ namedTasks.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Task) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 14).take 4 = ["מָה", "הֶן", "דְּבָרִים", "שֶׁלְּיִיחוּד."] ∧
     (words.drop 18).take 12 = ["סָכָה", "לְהוֹן", "אֶת", "גּוּפָן", "וּמְרַחֶצֶת", "לְהוֹן", "אֶת", "פְּנֵיהֶן", "וּמוֹזֶגֶת", "לְהוֹן", "אֶת", "הַכּוֹס."]) ∧
    (privateTask x ↔ x ≠ .other) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [privateTask, namedTasks]

end Talmud.AmmiWidowPrivateServices
