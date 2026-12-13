import VerifiedTalmud.Catalog
/-! 10:1:18. The three reported challenges concern ordinary death, an unanswered appeal and a safe return. Each occurs exactly once in the ordered encoding of Rabbi Shimon ben Lakish’s report. In the report’s ordering the condition of safe return belongs to the final example alone. It is absent from the pair involving Moses and Elijah. -/
namespace Talmud.LakishThreePropheticConditions
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "שְׁלֹשָׁה", "כָפְרוּ", "בִנְבוּאָתָן", "מִפְּנֵי", "פּוּנָרְיָיה", "וְאֵילּוּ", "הֵן.", "מֹשֶׁה", "וְאֵלִיָּהוּ", "וּמִיכָה.", "מֹשֶׁה", "אָמַר.", "אִם", "כְּמוֹת", "כָּל", "הָאָדָם", "יְמוּתוּן", "אֵלֶּה", "וגו׳.", "אֵלִיָּהוּ", "אָמַר.", "עֲנֵינִי", "יְי", "עֲנֵינִי", "וְיֵדְעוּ", "הָעָם", "הַזֶּה.", "וְאִם", "לָאו", "וְאַתָּה", "הֲסִיבּוֹתָ", "אֶת", "לִבָּם", "אֲחוֹרַנִּית.", "מִיכָה", "אָמַר.", "אִם", "שׁוֹב", "תָּשׁוּב", "בְּשָׁלוֹם", "לֹא", "דִיבֶּר", "יְי", "בִּי."]

inductive Test where | ordinaryDeath | noAnswer | safeReturn deriving DecidableEq
def casesListed := [Test.ordinaryDeath, .noAnswer, .safeReturn]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «moses» then decide ((words.drop 12).take 1 = ["מֹשֶׁה"]) else
  if p = «elijah» then decide ((words.drop 13).take 1 = ["וְאֵלִיָּהוּ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «moses» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 5).take 10 = ["שְׁלֹשָׁה", "כָפְרוּ", "בִנְבוּאָתָן", "מִפְּנֵי", "פּוּנָרְיָיה", "וְאֵילּוּ", "הֵן.", "מֹשֶׁה", "וְאֵלִיָּהוּ", "וּמִיכָה."] ∧
     (words.drop 17).take 7 = ["אִם", "כְּמוֹת", "כָּל", "הָאָדָם", "יְמוּתוּן", "אֵלֶּה", "וגו׳."] ∧
     (words.drop 26).take 6 = ["עֲנֵינִי", "יְי", "עֲנֵינִי", "וְיֵדְעוּ", "הָעָם", "הַזֶּה."] ∧
     (words.drop 41).take 8 = ["אִם", "שׁוֹב", "תָּשׁוּב", "בְּשָׁלוֹם", "לֹא", "דִיבֶּר", "יְי", "בִּי."]) ∧
    (casesListed.length = 3 ∧ casesListed.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «moses» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 12).take 3 = ["מֹשֶׁה", "וְאֵלִיָּהוּ", "וּמִיכָה."] ∧
     (words.drop 39).take 10 = ["מִיכָה", "אָמַר.", "אִם", "שׁוֹב", "תָּשׁוּב", "בְּשָׁלוֹם", "לֹא", "דִיבֶּר", "יְי", "בִּי."]) ∧
    (Test.safeReturn ∉ casesListed.take 2 ∧ casesListed.drop 2 = [.safeReturn]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LakishThreePropheticConditions
