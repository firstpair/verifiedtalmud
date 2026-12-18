import VerifiedTalmud.Catalog
/-! 25b:13. Shmuel HaKatan answers the people in 25b:12 who took early rain as praise. Model the two instructions to the servants as granting the request and refusing to hear the petitioner. Hold the grant fixed. The master’s willingness to listen is the missing information in an inference from prompt relief to favor. -/
namespace Talmud.TheServantWhoseRequestIsGranted
open Catalog

def words : List String := ["אמר", "להם", "אמשול", "לכם", "[משל]", "למה", "הדבר", "דומה", "לעבד", "שמבקש", "פרס", "מרבו", "אמר", "להם", "תנו", "לו", "ואל", "אשמע", "קולו"]

def context25bp12 : List String := ["ר'", "יהודה", "נשיאה", "גזר", "תעניתא", "וירדו", "להם", "גשמים", "לאחר", "הנץ", "החמה", "סבר", "לאשלומינהו", "א\"ל", "רבי", "אמי", "קודם", "חצות", "ואחר", "חצות", "שנינו", "שמואל", "הקטן", "גזר", "תעניתא", "וירדו", "להם", "גשמים", "קודם", "הנץ", "החמה", "כסבורין", "העם", "לומר", "שבחו", "של", "צבור", "הוא"]
abbrev favor1748 (grantFlag welcomed : Bool) := grantFlag && welcomed
def inPassage (p : Person) : Bool :=
  if p = «shmuel-the-little» then decide ((context25bp12.drop 21).take 4 = ["שמואל", "הקטן", "גזר", "תעניתא"]) else
  false

theorem textualCase (grantFlag : Bool) :
    (inPassage «shmuel-the-little» = true ∧
     (words.drop 8).take 4 = ["לעבד", "שמבקש", "פרס", "מרבו"] ∧
     (words.drop 14).take 5 = ["תנו", "לו", "ואל", "אשמע", "קולו"]) ∧
    (grantFlag = true → favor1748 grantFlag false = false) := by
  refine ⟨by decide, ?_⟩
  cases grantFlag <;> decide

theorem consequence (granted : Bool) :
    (inPassage «shmuel-the-little» = true ∧
     (words.drop 14).take 5 = ["תנו", "לו", "ואל", "אשמע", "קולו"]) ∧
    (favor1748 granted true ≠ favor1748 granted false ↔ granted = true) := by
  refine ⟨by decide, ?_⟩
  cases granted <;> decide

end Talmud.TheServantWhoseRequestIsGranted
