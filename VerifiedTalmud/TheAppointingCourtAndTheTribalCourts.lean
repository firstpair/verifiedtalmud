import VerifiedTalmud.Catalog
/-! 1:3:9. Read the shortened negative lemma with the opening mishna’s exception for the court of seventy-one. Authorized records that approval. Test membership in this particular appointment rule only. Approval alone cannot establish that the proposed court is for a tribe. -/
namespace Talmud.TheAppointingCourtAndTheTribalCourts
open Catalog

def words : List String := ["וְאֵין", "עוֹשִׂין", "סַנְהֶדְרָיוֹת", "לַשְּׁבָטִים.", "תַּלְמוּד", "לוֹמַר", "לִשְׁבָטֶיךָ", "וְשָׁפְטוּ", "אֶת", "הָעָם."]

abbrev appointment1168 (tribal authorized : Bool) := tribal && authorized

theorem textualCase (a : Bool) :
    ((words.drop 0).take 4 = ["וְאֵין", "עוֹשִׂין", "סַנְהֶדְרָיוֹת", "לַשְּׁבָטִים."] ∧
     (words.drop 4).take 6 = ["תַּלְמוּד", "לוֹמַר", "לִשְׁבָטֶיךָ", "וְשָׁפְטוּ", "אֶת", "הָעָם."]) ∧
    (appointment1168 true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    ((words.drop 4).take 6 = ["תַּלְמוּד", "לוֹמַר", "לִשְׁבָטֶיךָ", "וְשָׁפְטוּ", "אֶת", "הָעָם."]) ∧
    (appointment1168 t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheAppointingCourtAndTheTribalCourts
