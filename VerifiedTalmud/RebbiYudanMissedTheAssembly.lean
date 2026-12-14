import VerifiedTalmud.Catalog
/-! 9:3:3. The first flag marks heave that became impure by itself, the second impurity the robber caused. The mishna’s “here is yours” is read only for the first. Rebbi Mana is linked to rabbi-mana-(ii), Rebbi Yudan’s contemporary; the catalog keeps two entries with the same passages. The first flag marks a teaching already in the mishna, the second an explanation that limits the mishna. Rebbi Yudan objected that it was a mishna; Rebbi Mana answered that the mishna can be explained away. -/
namespace Talmud.RebbiYudanMissedTheAssembly
open Catalog

def words : List String := ["רִבִּי", "יוּדָן", "לָא", "נְחִית", "לְבֵית", "וַועֲדָא.", "קָם", "עִם", "רִבִּי", "מָנָא.", "אֲמַר", "לֵיהּ.", "מַה", "חִידּוּת", "הֲוָה", "לְכוֹן", "בְּבֵי", "מִדְרָשָׁא", "יוֹמָא", "דֵין.", "אֲמַר", "לֵיהּ.", "מִילָּה", "פַלָּן.", "אָמַר", "לֵיהּ.", "וְלֹא", "מַתְנִיתָא", "הִיא.", "תְּרוּמָה", "וְנִטְמֵאת.", "אָמַר", "לֵיהּ.", "תִּיפְתָּר", "בְּשֶׁנִּיטְמֵאת", "מֵאֵילֶיהָ", "וְלֵית", "שְׁמַע", "מִינָּהּ", "כְּלוּם."]

abbrev returnsAsIs (byItself robberCaused : Bool) : Bool := byItself && !robberCaused
abbrev newTeaching (inMishnah explainedAway : Bool) : Bool := !inMishnah || explainedAway

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 0).take 3 = ["רִבִּי", "יוּדָן", "לָא"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 7).take 3 = ["עִם", "רִבִּי", "מָנָא."]) else
  false

theorem textualCase (b r : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 33).take 3 = ["תִּיפְתָּר", "בְּשֶׁנִּיטְמֵאת", "מֵאֵילֶיהָ"]) ∧
    (returnsAsIs b r = true ↔ (b = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

theorem consequence (m e : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 26).take 5 = ["וְלֹא", "מַתְנִיתָא", "הִיא.", "תְּרוּמָה", "וְנִטְמֵאת."]) ∧
    (newTeaching m e = true ↔ (m = false ∨ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.RebbiYudanMissedTheAssembly
