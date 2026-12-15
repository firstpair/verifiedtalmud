import VerifiedTalmud.Catalog
/-! 4:10:3. Reply 1 is “may you succeed” (אישר), reply 2 “peace upon you”; view 0 is the one who said “plough it well; I will rent it from you after the Sabbatical”, view 1 the one who said “may you succeed”. For view 0 the greeting is “may you succeed”. Rebbi Immi is rabbi-ammi; his partner Rebbi Ḥiyya (רבי חייה) is left unnamed, since the text does not settle which Ḥiyya. For view 1, “may you succeed” is said to the gentile and a Jew is greeted with “peace upon you”. -/
namespace Talmud.MaySucceedAndPeaceUponYou
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "וְרִבִּי", "אִמִּי.", "חַד", "אָמַר.", "חֲרוֹשׁ", "בָּהּ", "טַבָּאוּת", "וָאֲנָא", "נְסַב", "לָהּ", "מִינָּךְ", "בָּתָר", "שְׁמִיטְּתָה.", "וְחַד", "אָמַר.", "אַיַּשֵּׁר.", "מָאן", "דְּאָמַר.", "חֲרוֹשׁ", "בָּהּ", "טַבָּאוּת", "וָאֲנָה", "נְסַב", "לָהּ", "מִינָּךְ", "בָּתָר", "שְׁמִיטְּתָה.", "מָהוּ", "שׁוֹאֲלִין", "בִּשְׁלוֹמָן.", "אַיַּשֵּׁר.", "וּמָאן", "דְּאָמַר", "לְגוֹי.", "אַיַּשֵּׁר.", "מָהוּ", "שׁוֹאֲלִין", "בִּשְׁלוֹמָן", "שֶׁל", "יִשְׂרָאֵל.", "שָׁלוֹם", "עֲלֵיכֶם."]

abbrev reply (view : Nat) (toGentile : Bool) : Nat := if toGentile then 1 else (if view = 0 then 1 else 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 2 = ["וְרִבִּי", "אִמִּי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 31).take 2 = ["בִּשְׁלוֹמָן.", "אַיַּשֵּׁר."]) ∧
    (reply 0 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 39).take 5 = ["בִּשְׁלוֹמָן", "שֶׁל", "יִשְׂרָאֵל.", "שָׁלוֹם", "עֲלֵיכֶם."]) ∧
    (reply 1 true = 1 ∧ reply 1 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaySucceedAndPeaceUponYou
