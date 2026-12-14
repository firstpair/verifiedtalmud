import VerifiedTalmud.Catalog
/-! 8:10:3. The flag ranges over the cases at issue. He says the rule of leaving does not apply. A true flag marks a case before Rabbi Yoḥanan, a false flag one before Resh Lakish, as Rabbi Imi reports. -/
namespace Talmud.NoCompulsionToLeave
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "לֵית", "בָּהּ", "תֵּצֵא.", "אָמַר", "רִבִּי", "אִימִּי.", "כַּמָּה", "קוּפִּין", "דְּעוֹבְדָא", "הֲוָה", "עֲלִיל", "קוֹמֵי", "רִבִּי", "יוֹחָנָן", "וְקוֹמֵי", "רֵישׁ", "לָקִישׁ", "וְאִינּוּן", "אָמְרִין.", "פּוּק", "וְשַׁלֵּם", "כְּרִבִּי", "עֲקִיבָה."]

abbrev mustLeave (_case : Bool) := false
abbrev ruledLikeAkiva (_beforeYohanan : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-ammi» then decide ((words.drop 8).take 1 = ["אִימִּי."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 2 = ["רֵישׁ", "לָקִישׁ"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 1 = ["עֲקִיבָה."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 3 = ["לֵית", "בָּהּ", "תֵּצֵא."]) ∧
    (mustLeave c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 4 = ["פּוּק", "וְשַׁלֵּם", "כְּרִבִּי", "עֲקִיבָה."]) ∧
    (ruledLikeAkiva y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.NoCompulsionToLeave
