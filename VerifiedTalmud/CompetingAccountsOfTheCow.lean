import VerifiedTalmud.Catalog
import VerifiedTalmud.OvernightCustody
/-! 8:2:1. Follow the Hebrew speaker labels. The lender alleges a loan and the renter alleges rental. The uncertainty can concern the particular animal, day or part of the day. Among the four pairs of answers, two certain but opposing accounts require the renter’s oath. Two professions of ignorance divide the loss. Neither is a unilateral denial. Separate uncertainty about the event from the following dispute over its legal classification. In the earlier overnight model, home stabling custom fixes the liability flag. -/
namespace Talmud.CompetingAccountsOfTheCow
open Catalog

def words : List String := ["משנה:", "הַשּׁוֹאֵל", "אֶת", "הַפָּרָה", "שְׁאָלָהּ", "חֲצִי", "יוֹם", "וּשְׂכָרָהּ", "חֲצִי", "יוֹם", "שְׁאָלָהּ", "הַיּוֹם", "וּשְׂכָרָהּ", "לְמָחָר", "שָׂכַר", "אַחַת", "וְשָׁאַל", "אַחַת", "הַמַּשְׁאִיל", "אוֹמֵר", "שְׁאוּלָה", "מֵתָה", "בְּיוֹם", "שֶׁהָיְתָה", "שְׁאוּלָה", "מֵתָה", "בְּשָׁעָה", "שֶׁהָיְתָה", "שְׁאוּלָה", "מֵתָה", "וְהַלָּה", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "חַיָיב.", "הַשּׂוֹכֵר", "אוֹמֵר", "שְׂכוּרָה", "מֵתָה", "בְּיוֹם", "שֶׁהָיְתָה", "שְׂכוּרָה", "מֵתָה", "בְּשָׁעָה", "שֶׁהָיְתָה", "שְׂכוּרָה", "מֵתָה", "וְהַלָּה", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "פָּטוּר.", "זֶה", "אוֹמֵר", "שְׁאוּלָה", "וְזֶה", "אוֹמֵר", "שְׂכוּרָה", "יִשָּׁבַע", "הַשּׂוֹכֵר", "שֶׁהַשְּׂכוּרָה", "מֵתָה.", "זֶה", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "וְזֶה", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "יַחֲלוֹקוּ."]
def context8s2p2 : List String := ["הלכה:", "הַשּׁוֹאֵל", "אֶת", "הַפָּרָה", "כול׳.", "לָיְלָה", "שֶׁבֵּנְתַיִים", "מָהוּ.", "אִיתָ", "מְרִין.", "דֶּרֶךְ", "הַפָּרוֹת", "לָלוּן", "עַל", "בְּעָלֵיהֶן", "וְזוֹ", "עַל", "יְדֵי", "שֶׁשּׂוֹכְרָהּ", "אֶצְלוֹ", "לא", "לָנָה", "כִּשְׁאוּלָה", "הִיא", "אֶצְלָהּ", "וְהוּא", "חַיָיב.", "וְאִיתָ", "מְרִין.", "אֵין", "דֶּרֶךְ", "הַפָּרוֹת", "לָלוּן", "עַל", "בְּעָלֵיהֶן", "וְזוֹ", "כִּשְׂכוּרָה", "אֶצְלוֹ", "וּפָטוּר."]


inductive Outcome where
  | pay | exempt | swear | splitLoss
  deriving DecidableEq
def verdict (lenderCertain renterCertain : Bool) :=
  if lenderCertain then
    if renterCertain then Outcome.swear else .pay
  else
    if renterCertain then Outcome.exempt else .splitLoss

theorem oneCertainAccount (l r : Bool) :
    ((words.drop 18).take 4 = ["הַמַּשְׁאִיל", "אוֹמֵר", "שְׁאוּלָה", "מֵתָה"] ∧
     (words.drop 30).take 5 = ["וְהַלָּה", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "חַיָיב."] ∧
     (words.drop 35).take 4 = ["הַשּׂוֹכֵר", "אוֹמֵר", "שְׂכוּרָה", "מֵתָה"] ∧
     (words.drop 47).take 5 = ["וְהַלָּה", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "פָּטוּר."]) ∧
    ((verdict l r = .pay ↔ l = true ∧ r = false) ∧ (verdict l r = .exempt ↔ l = false ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

theorem twoReplies (l r : Bool) :
    ((words.drop 58).take 4 = ["יִשָּׁבַע", "הַשּׂוֹכֵר", "שֶׁהַשְּׂכוּרָה", "מֵתָה."] ∧
     (words.drop 62).take 9 = ["זֶה", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "וְזֶה", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "יַחֲלוֹקוּ."]) ∧
    ((verdict l r = .swear ↔ l = true ∧ r = true) ∧ (verdict l r = .splitLoss ↔ l = false ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

theorem overnight (home loan liable : Prop) :
    ((context8s2p2.drop 5).take 3 = ["לָיְלָה", "שֶׁבֵּנְתַיִים", "מָהוּ."] ∧
     (words.drop 10).take 4 = ["שְׁאָלָהּ", "הַיּוֹם", "וּשְׂכָרָהּ", "לְמָחָר"]) ∧
    (OvernightCustody.custody home loan liable → (liable ↔ home)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact (OvernightCustody.custom home loan liable h).1

end Talmud.CompetingAccountsOfTheCow
