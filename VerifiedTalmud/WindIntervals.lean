import VerifiedTalmud.Catalog
/-! 6:4:4. Conclusions about the ordinary wind alone. -/
namespace Talmud.WindIntervals
open Catalog

def words : List String := ["תַּמָּן", "אָמְרִין.", "בְּרוּחַ", "שֶׁלְּאוֹנְסִין", "הִיא", "מַתְנִיתָא.", "אֲבָל", "בְּרוּחַ", "שֶׁהָעוֹלָם", "מִתְנָהֵג", "בּוֹ", "חַיָיב.", "רִבִּי", "יוֹחָנָן", "וְרֵישׁ", "לָקִישׁ", "תְּרֵיהוֹן", "אָמְרִין.", "אֲפִילוּ", "רוּחַ", "שֶׁהָעוֹלָם", "מִתְנָהֵג", "בּוֹ", "פָּטוּר.", "שֶׁפְּעָמִים", "בָּא", "פְּעָמִים", "לֹא", "בָא."]

def ruling (p : Option Person) :=
  match p with
  | none => words[11]?
  | some a => if a = «rabbi-yochanan-b-napacha» ∨ a = «rabbi-shimon-b-lakish» then words[23]? else none
theorem opposition : (words.drop 8).take 3 = (words.drop 20).take 3 ∧
    ruling (some «rabbi-yochanan-b-napacha») = ruling (some «rabbi-shimon-b-lakish») ∧ ruling none ≠ ruling (some «rabbi-yochanan-b-napacha») := by decide
theorem exemptions (p : Person) : ruling (some p) = some "פָּטוּר." ↔ p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-shimon-b-lakish» := by
  have e : words[23]? = some "פָּטוּר." := by decide
  simp [ruling,e]
  grind

end Talmud.WindIntervals
