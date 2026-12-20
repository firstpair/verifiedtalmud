import VerifiedTalmud.Catalog
import VerifiedTalmud.ThreeClaimants
/-! 1:2:1. Treat the animal’s divisible value as two n units. With no unused value, two holdings at least half force the stated equal division. Consider only the stated joint possession cases. Agreement already suffices for dispensing with an oath. Compare an indivisible unit of account for one asset in both stories. A common value must allow halves and thirds. The personal status claims in Huna’s report are separate. -/
namespace Talmud.TwoRidersAndThreeClaimants
open Catalog

def words : List String := ["משנה:", "הָיוּ", "שְׁנַיִם", "רוֹכְבִין", "עַל", "גַּבֵּי", "בְהֵמָה", "אוֹ", "שֶׁהָיָה", "אֶחָד", "רוֹכֵב", "וְאֶחָד", "מְהַלֵּךְ.", "זֶה", "אוֹמֵר", "כּוּלָּהּ", "שֶׁלִּי", "וְזֶה", "אוֹמֵר", "כּוּלָּהּ", "שֶׁלִּי.", "זֶה", "יִשָּׁבַע", "שֶׁאֵין", "לוֹ", "בָהּ", "פָחוּת", "מֵחֶצְיָיהּ", "וְזֶה", "יִשָּׁבַע", "שֶׁאֵין", "לוֹ", "בָהּ", "פָחוּת", "מֵחֶצְיָיהּ", "וְיַחֲלוֹקוּ.", "בִּזְמַן", "שֶׁהֵן", "מוֹדִין", "אוֹ", "שֶׁיֵּשׁ", "להֶן", "עֵדִים", "חוֹלְקִין", "בְּלֹא", "שְׁבוּעָה."]
def context1s2p2 : List String := ["הלכה:", "הָיוּ", "שְׁנַיִם", "רוֹכְבִין", "עַל", "גַּבֵּי", "בְהֵמָה", "כול׳.", "אָמַר", "רִבִּי", "חוּנָא.", "תַּנֵּיי", "תַּמֵּן.", "אִשָּׁה", "שֶׁהָיְתָה", "רְכוּבָה", "עַל", "גַּבֵּי", "בְהֵמָה", "וּשְׁנַיִם", "מִנְהִיגִין", "אוֹתָהּ.", "וְאוֹמֶרֶת.", "אֵילּוּ", "עֲבָדַיי", "וְהַחֲמוֹר", "וְהַמַּשְּׂאוּי", "שֶׁלִּי.", "וְזֶה", "אוֹמֵר.", "זוֹ", "אִשְׁתִּי", "וְזֶה", "עַבְדִּי", "וְהַחֲמוֹר", "וְהַמַּשְּׂאוּי", "שֶׁלִּי.", "וְזֶה", "אוֹמֵר.", "זוֹ", "אִשְׁתִּי", "וְזֶה", "עַבְדִּי", "וְהַחֲמוֹר", "וְהַמַּשְּׂאוּי", "שֶׁלִּי.", "צְרִיכָה", "גֵט", "מִשְּׁנֵיהֶן.", "וּצְרִיכָה", "לְשַׁחְרֵר", "אֶת", "שְׁנֵיהֶן.", "וּשְׁנֵיהֶן", "מְשַׁחְרְרִין", "זֶה", "אֶת", "זֶה.", "וּבַחֲמוֹר", "וּבְמַשְּׁאוּי", "שְׁלָשְׁתָּן", "שָׁוִין."]


def oath (agreed witnessed : Bool) := !(agreed || witnessed)
def halves (n : Nat) := ∃ x, n = 2*x

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((context1s2p2.drop 8).take 3 = ["אָמַר", "רִבִּי", "חוּנָא."]) else
  false

theorem divisionUnderOath (a b n : Nat) :
    ((words.drop 21).take 15 = ["זֶה", "יִשָּׁבַע", "שֶׁאֵין", "לוֹ", "בָהּ", "פָחוּת", "מֵחֶצְיָיהּ", "וְזֶה", "יִשָּׁבַע", "שֶׁאֵין", "לוֹ", "בָהּ", "פָחוּת", "מֵחֶצְיָיהּ", "וְיַחֲלוֹקוּ."]) ∧
    (a + b = 2*n → n ≤ a → n ≤ b → a = n ∧ b = n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem evidence (a : Bool) :
    ((words.drop 36).take 10 = ["בִּזְמַן", "שֶׁהֵן", "מוֹדִין", "אוֹ", "שֶׁיֵּשׁ", "להֶן", "עֵדִים", "חוֹלְקִין", "בְּלֹא", "שְׁבוּעָה."]) ∧
    (oath a true ≠ oath a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem anotherClaimant (n : Nat) :
    (inPassage «rebbi-huna» = true ∧
     (context1s2p2.drop 58).take 4 = ["וּבַחֲמוֹר", "וּבְמַשְּׁאוּי", "שְׁלָשְׁתָּן", "שָׁוִין."] ∧
     (words.drop 13).take 8 = ["זֶה", "אוֹמֵר", "כּוּלָּהּ", "שֶׁלִּי", "וְזֶה", "אוֹמֵר", "כּוּלָּהּ", "שֶׁלִּי."]) ∧
    ((halves n ∧ ThreeClaimants.equal «rebbi-huna» n) ↔ ∃ k, n = 6*k) := by
  refine ⟨by decide, ?_⟩
  simp [halves, ThreeClaimants.equal]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨n/6, by omega⟩
  · rintro ⟨k,rfl⟩
    exact ⟨⟨3*k,by omega⟩,⟨2*k,by omega⟩⟩

end Talmud.TwoRidersAndThreeClaimants
