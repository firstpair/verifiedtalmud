import VerifiedTalmud.Catalog
/-! 8:7:1. The first flag selects Rabbi Eliezer’s view; the second says the exchange came to light only after some time. The first opinion has her leave both husbands with all the consequences, so the bill is not valid either way. Rabbi Eliezer holds that if the exchange came out immediately it is no bill of divorce, but if it came out later it is valid, since the first husband cannot destroy the rights of the second. -/
namespace Talmud.ExchangedBillAndReceiptEliezer
open Catalog

def words : List String := ["משנה:", "כָּתַב", "הַסּוֹפֵר", "וְטָעָה", "וְנָתַן", "גֵּט", "לָאִשָּׁה", "וְשׁוֹבָר", "לָאִישׁ", "וְנָתְנוּ", "זֶה", "לָזֶה", "וּלְאַחַר", "הַזְּמַן", "הֲרֵי", "הַגֵּט", "יוֹצֵא", "מִיַּד", "הָאִישׁ", "וְהַשּׁוֹבָר", "מִיַּד", "הָאִשָּׁה", "תֵּצֵא", "מִזֶּה", "וּמִזֶּה", "וְכָל", "הַדְּרָכִים", "הָאֵילּוּ", "בָהּ.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "אִם", "לְאַלְתָּר", "יָצָא", "אֵין", "זֶה", "גֵט", "אִם", "לְאַחַר", "זְמָן", "יָצָא", "הֲרֵי", "זֶה", "גֵט.", "שֶׁלֹּא", "הַכֹּל", "מִן", "הָרִאשׁוֹן", "לְאַבֵּד", "זְכוּתוֹ", "שֶׁלַּשֵּׁינִי."]

abbrev billValid (eliezerView foundLater : Bool) : Bool := eliezerView && foundLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 29).take 4 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "אִם"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 3 = ["תֵּצֵא", "מִזֶּה", "וּמִזֶּה"]) ∧
    (billValid false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 7 = ["אִם", "לְאַחַר", "זְמָן", "יָצָא", "הֲרֵי", "זֶה", "גֵט."]) ∧
    (billValid true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ExchangedBillAndReceiptEliezer
