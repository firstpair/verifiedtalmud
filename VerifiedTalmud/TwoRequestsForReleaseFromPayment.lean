import VerifiedTalmud.Catalog
/-! 6:8:10. Both instructions offer two hundred and say pay on my behalf. Compare the quantity and the three words after the denomination. Each substitutes a request for release, naming the treasury in one case and public service in the other. The two spellings of release me differ. -/
namespace Talmud.TwoRequestsForReleaseFromPayment
open Catalog

def words : List String := ["תַּנִּי", "לֹא", "יֹאמַר", "אָדָם", "לַחֲבֵירוֹ", "הֵילָךְ", "מָאתַיִם", "דֵּינַר", "וּשְׁקוֹל", "עַל", "יָדִי", "לָאוֹצָר", "אֶלָּא", "אוֹמֵר", "הוּא", "לוֹ", "פָּרְשֵׁנִי", "מִן", "הָאוֹצָר.", "וְכֵן", "לֹא", "יֹאמַר", "אָדָם", "לַחֲבֵירוֹ", "הֵילָךְ", "מָאתַיִם", "זוּז", "וּשְׁקוֹל", "עַל", "יָדִי", "לָאוֹמָנוּת", "אֶלָּא", "אוֹמֵר", "הוּא", "לוֹ", "פָּרְשֵׁינִי", "מִן", "הָאוֹמָנוּת."]

abbrev requests371 := (words.drop 1 |>.take 18, words.drop 20)

theorem textualCase  :
    ((words.drop 5).take 7 = ["הֵילָךְ", "מָאתַיִם", "דֵּינַר", "וּשְׁקוֹל", "עַל", "יָדִי", "לָאוֹצָר"] ∧
     (words.drop 16).take 3 = ["פָּרְשֵׁנִי", "מִן", "הָאוֹצָר."]) ∧
    (requests371.1[5]? = some "מָאתַיִם" ∧ requests371.1[5]? = requests371.2[5]? ∧ (requests371.1.drop 7).take 3 = (requests371.2.drop 7).take 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 7 = ["הֵילָךְ", "מָאתַיִם", "זוּז", "וּשְׁקוֹל", "עַל", "יָדִי", "לָאוֹמָנוּת"] ∧
     (words.drop 35).take 3 = ["פָּרְשֵׁינִי", "מִן", "הָאוֹמָנוּת."]) ∧
    (requests371.1.drop 15 = ["פָּרְשֵׁנִי","מִן","הָאוֹצָר."] ∧ requests371.2.drop 15 = ["פָּרְשֵׁינִי","מִן","הָאוֹמָנוּת."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRequestsForReleaseFromPayment
