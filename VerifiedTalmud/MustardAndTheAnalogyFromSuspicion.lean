import VerifiedTalmud.Catalog
/-! 9:1:5. Treat lack of suspicion as a sufficient reason for permission. Requiring this same reason in both the mustard example and the new case excludes suspicion in either. Across all permission rules honoring this sufficient reason, permission is forced exactly in the absence of suspicion. Suspicion by itself does not force prohibition. -/
namespace Talmud.MustardAndTheAnalogyFromSuspicion
open Catalog

def words : List String := ["מַהוּ", "שֶׁיְּהוּ", "אֲסוּרִין", "מִשּׁוּם", "סְפִחִין", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "סְפִחֵי", "חַרְדָּל", "מוּתָּרִין", "שֶׁלֹּא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה.", "לֹא", "אָמְרוּ", "אֶלָּא", "שֶׁלֹּא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה", "וְאֵלּוּ", "הוֹאִיל", "וְלֹא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה", "יְהוּ", "מוּתָּרִין."]

def reason (suspected : Bool) := !suspected

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (m n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 8 = ["סְפִחֵי", "חַרְדָּל", "מוּתָּרִין", "שֶׁלֹּא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה."] ∧
     (words.drop 27).take 9 = ["וְאֵלּוּ", "הוֹאִיל", "וְלֹא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה", "יְהוּ", "מוּתָּרִין."]) ∧
    ((reason m && reason n) = true ↔ (m || n) = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 8 = ["לֹא", "אָמְרוּ", "אֶלָּא", "שֶׁלֹּא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה"]) ∧
    ((∀ allow : Bool → Bool, allow false = true → allow s = true) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have hs := h reason rfl
    simpa [reason] using hs
  · rintro rfl allow h
    exact h

end Talmud.MustardAndTheAnalogyFromSuspicion
