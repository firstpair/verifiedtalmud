import VerifiedTalmud.Catalog
/-! 2:1:3. This is a question posed about Resh Lakish. Leave the classification of doubt as a lapse open. The comparison isolates the proposed route to liability without inferring a ruling from the next paragraph’s separate dispute. -/
namespace Talmud.DoubtAsALapseForReshLakish
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרֵישׁ", "לָקִישׁ.", "נִיטְמָא", "וְנַעֲשֶׁה", "לוֹ", "הַדָּבָר", "סָפֵק", "מָהוּ", "שֶׁיֵּיעָשֶׂה", "אֶצְלוֹ", "כְּהֶעֱלֵם", "דָּבָר", "וְיהֵא", "חַיָיב.", "דֵּין", "כְּדַעְתֵּיהּ", "וְדֵין", "כְּדַעְתֵּיהּ.", "דְּאִיתְפַּלְּגוֹן."]

abbrev inquiry1204 (likeLapse otherConditions : Bool) := («rabbi-shimon-b-lakish», likeLapse && otherConditions)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 2 = ["דְּרֵישׁ", "לָקִישׁ."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 16 = ["עַל", "דַּעְתֵּיהּ", "דְּרֵישׁ", "לָקִישׁ.", "נִיטְמָא", "וְנַעֲשֶׁה", "לוֹ", "הַדָּבָר", "סָפֵק", "מָהוּ", "שֶׁיֵּיעָשֶׂה", "אֶצְלוֹ", "כְּהֶעֱלֵם", "דָּבָר", "וְיהֵא", "חַיָיב."]) ∧
    ((inquiry1204 l true).1 = «rabbi-shimon-b-lakish» ∧ ((inquiry1204 l true).2 = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 12 = ["נִיטְמָא", "וְנַעֲשֶׁה", "לוֹ", "הַדָּבָר", "סָפֵק", "מָהוּ", "שֶׁיֵּיעָשֶׂה", "אֶצְלוֹ", "כְּהֶעֱלֵם", "דָּבָר", "וְיהֵא", "חַיָיב."]) ∧
    ((inquiry1204 true c).2 ≠ (inquiry1204 false c).2 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DoubtAsALapseForReshLakish
