import VerifiedTalmud.Catalog
/-! 5:3:8. In the objection to Rabbi Zeira, two readers or two translators both present the difficulty of overlapping voices. The limit of one voice per role is unchanged by exchanging the two counts. With one reader and at least one translator, a readers-only limit passes every case. The two-role test then singles out exactly one translator. -/
namespace Talmud.TwoReadersOrTwoTranslators
open Catalog

def words : List String := ["תַּנִּי", "לֹא", "יְהוּ", "שְׁנַיִם", "קוֹרִין", "בַּתּוֹרָה", "וְאֶחָד", "מְתַרְגֵּם.", "אָמַר", "רִבִּי", "זְעִירָא", "מִפְּנֵי", "הַבְּרָכָה.", "וְהָתַנִּי", "לֹא", "יְהוּ", "שְׁנַיִם", "מְתַרְגְּמִין", "וְאֶחָד", "קוֹרֵא", "אִית", "לָךְ", "מֵימַר", "מִפְּנֵי", "הַבְּרָכָה", "אֶלָּא", "מִשּׁוּם", "שְׁאֵין", "שְׁנֵי", "קוֹלוֹת", "נִכְנָסִין", "לְתוֹךְ", "אוֹזֶן", "אַחַת."]

def voices (readers translators : Nat) := readers ≤ 1 ∧ translators ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 9).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (r t : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 1).take 7 = ["לֹא", "יְהוּ", "שְׁנַיִם", "קוֹרִין", "בַּתּוֹרָה", "וְאֶחָד", "מְתַרְגֵּם."] ∧
     (words.drop 14).take 6 = ["לֹא", "יְהוּ", "שְׁנַיִם", "מְתַרְגְּמִין", "וְאֶחָד", "קוֹרֵא"]) ∧
    (voices r t ↔ voices t r) := by
  refine ⟨by decide, ?_⟩
  unfold voices
  omega

theorem consequence (t : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 11).take 2 = ["מִפְּנֵי", "הַבְּרָכָה."] ∧
     (words.drop 25).take 9 = ["אֶלָּא", "מִשּׁוּם", "שְׁאֵין", "שְׁנֵי", "קוֹלוֹת", "נִכְנָסִין", "לְתוֹךְ", "אוֹזֶן", "אַחַת."]) ∧
    (0 < t → (voices 1 t ↔ t = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold voices
  omega

end Talmud.TwoReadersOrTwoTranslators
