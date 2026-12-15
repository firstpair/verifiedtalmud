import VerifiedTalmud.Catalog
/-! 10:3:11–12. The first flag marks that the lender says he remits, the second that his right hand is stretched out to receive. He says it softly while his hand is out, so he accepts the repayment. The numbers are the collections he is honored for and those he knows. One who knows one collection and is honored for two must tell them. Jerusalem Talmud Rebbi Yose is taken to be rabbi-yose-b-zevida, as the project assumes. -/
namespace Talmud.RemittingADebtInASoftVoice
open Catalog

def paragraph11 : List String := ["הַמַּחֲזִיר", "חוֹב", "בַּשְּׁבִיעִית", "וְאוֹמֵר", "לוֹ", "מְשַׁמֵּיט", "אָנִי", "רוּחַ", "חֲכָמִים", "נוֹחָה", "הִימֶּינּוּ.", "רַב", "הוּנָא", "אָמַר", "בְּשָׂפָה", "רָפָה.", "וְהַיָּמִין", "פְּשׁוּטָה", "לְקַבֵּל."]
def paragraph12 : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "הָדָא", "אָמְרָה", "בַּר", "נַשׁ", "דְּתַנֵּי", "חָדָא", "מֵיכְלָא", "וְהוּא", "אֲזַל", "לְאָתָר", "וְאִינּוּן", "מוֹקְרִין", "לֵיהּ", "בְּגִין", "תַּרְתֵּיי", "צָרִיךְ", "מֵימַר", "לוֹן", "אֲנָא", "חָדָא", "מֵיכְלָא", "אֲנָא", "חֲכַם."]

def words : List String := paragraph11 ++ paragraph12
abbrev accepts (saysRemit handOut : Bool) : Bool := saysRemit && handOut
abbrev mustTell (honoredFor knows : Nat) : Bool := decide (knows < honoredFor)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 11).take 3 = ["רַב", "הוּנָא", "אָמַר"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 19).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 13).take 2 = ["אָמַר", "בְּשָׂפָה"]) ∧
    (accepts true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 37).take 3 = ["צָרִיךְ", "מֵימַר", "לוֹן"]) ∧
    (mustTell 2 1 = true ∧ mustTell 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemittingADebtInASoftVoice
